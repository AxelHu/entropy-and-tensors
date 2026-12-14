import NetworkKernels.Cover

/-!
# Functional dependencies, joint sizes and arbitrary source bases

A basis is a collection of independent quotient symbols determining
the word. The same cover preserves every basis and every dependency.
-/
namespace NetworkKernels
open Subgroup

variable {G : Type*} [Group G] {ι : Type} [Fintype ι] {A : ι → Subgroup G}
variable {J : Type*}

noncomputable def cost (A : ι → Subgroup G) (N : Subgroup G) : ℕ :=
  ∏ i, (N.subgroupOf (A i)).index

def Basis [Fintype J] (B : J → Subgroup G) : Prop :=
  (⨅ j, B j) = ⊥ ∧ (∏ j, (B j).index) = Nat.card G

lemma restrict_meet (S : Subgroup G) (N : J → Subgroup G) :
    (⨅ j, N j).subgroupOf S = ⨅ j, (N j).subgroupOf S := by
  ext x
  change x.val ∈ (⨅ j, N j) ↔ x ∈ _
  rw [mem_iInf, mem_iInf]
  rfl

lemma dependency (S L : Subgroup G) (N : J → Subgroup G) (h : (⨅ j, N j) ≤ L) :
    (⨅ j, (N j).subgroupOf S) ≤ L.subgroupOf S := by
  rw [← restrict_meet]
  exact fun _ hx => h hx

lemma Cover.cost_dvd [Finite G] (ha : Cover A) (N : Subgroup G) (hn : N.Normal) :
    cost A N ∣ N.index := by
  obtain ⟨m,hm⟩ := ha.large N hn
  refine ⟨m,?_⟩
  apply Nat.mul_right_cancel (show 0 < Nat.card N from Nat.card_pos)
  rw [N.index_mul_card, ← ha.size,mul_assoc, mul_comm m, ← hm]
  unfold cost
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => (index_mul_card _).symm

lemma Cover.joint_dvd [Finite G] (ha : Cover A) (N : J → Subgroup G)
    (hn : ∀ j, (N j).Normal) :
    (∏ i, (⨅ j, (N j).subgroupOf (A i)).index) ∣ (⨅ j, N j).index := by
  simp_rw [← restrict_meet]
  exact ha.cost_dvd _ (normal_iInf_normal hn)

private lemma prod_rigid {I : Type*} [Fintype I] (a b : I → ℕ)
    (ha : ∀ i, 0 < a i) (h : ∀ i, a i ≤ b i)
    (hb : (∏ i, b i) ≤ ∏ i, a i) : ∀ i, a i = b i := by
  intro i
  by_contra hn
  exact Nat.not_lt.mpr hb (Finset.prod_lt_prod (fun j _ => ha j)
    (fun j _ => h j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (h i) hn⟩)

private lemma ipos [Finite G] (N : Subgroup G) : 0 < N.index := by
  rw [index_eq_card]
  exact Nat.card_pos

theorem Cover.preserve [Finite G] [Fintype J] (ha : Cover A) (B : J → Subgroup G)
    (hn : ∀ j, (B j).Normal) (hb : Basis B) :
    (∀ i, Basis (fun j => (B j).subgroupOf (A i))) ∧
      ∀ j, cost A (B j) = (B j).index := by
  have h0 (i) : (⨅ j, (B j).subgroupOf (A i)) = ⊥ := by
    rw [← restrict_meet, hb.1]
    ext x
    simp
  let row (i) := ∏ j, ((B j).subgroupOf (A i)).index
  have hi (i) : Nat.card (A i) ≤ row i := by
    have hle := index_iInf_le (fun j => (B j).subgroupOf (A i))
    rw [h0, index_bot] at hle
    exact hle
  have hj (j) : cost A (B j) ≤ (B j).index :=
    Nat.le_of_dvd (ipos _) (ha.cost_dvd _ (hn j))
  have swap : (∏ i, row i) = ∏ j, cost A (B j) := Finset.prod_comm
  have le1 := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => Nat.zero_le _)
    (fun i _ => hi i)
  have le2 := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => Nat.zero_le _)
    (fun j _ => hj j)
  constructor
  · intro i
    refine ⟨h0 i,(prod_rigid (fun i => Nat.card (A i)) row
      (fun _ => Nat.card_pos) hi ?_ i).symm⟩
    rw [swap, ha.size, ← hb.2]
    exact le2
  · refine prod_rigid (fun j => cost A (B j)) (fun j => (B j).index)
      (fun _ => Finset.prod_pos (fun _ _ => ipos _)) hj ?_
    rw [hb.2, ← swap, ← ha.size]
    exact le1

end NetworkKernels
