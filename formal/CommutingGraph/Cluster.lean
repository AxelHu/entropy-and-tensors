import CommutingGraph.Pivot
import Mathlib.GroupTheory.IndexNormal

/-! Bounded-class subgroups contain two-step subgroups of explicitly bounded ambient index. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {A B : Subgroup H} {r d : ℕ}

lemma cluster (hr : A.index ≤ r) (hd : 0 < d) (h : ∀ z ∈ A, z ∈ ball H d) :
    ∃ B : Subgroup H, B.index ≤ r * (d * d^d) ∧ Two B := by
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image (cells A) (fun z => (rowSet A z).card)
    ⟨1,cells_mem.mpr (one_mem _)⟩
  rw [cells_mem] at hx
  let S := rowSet A x
  have reps (t : S) : ∃ y ∈ A, ⁅x,y⁆ = t.val := by
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp t.property
    exact ⟨y,cells_mem.mp hy,he⟩
  choose g hg hr' using reps
  let F (t : S) := centralizer ({g t} : Set H)
  let B := A ⊓ (centralizer {x} ⊓ ⨅ i, F i)
  refine ⟨B,?_,pivot (A:=A) inf_le_left hx ?_ (fun z hz => hm z (cells_mem.mpr hz)) ?_⟩
  · have hf : (⨅ i, F i).index ≤ d ^ d := by
      have hb : S.card ≤ d :=
        (Finset.card_le_card (row_mono (le_top : A ≤ ⊤) x)).trans
          ((row_index x).le.trans (ball_mem.mp (h x hx)))
      refine (Subgroup.index_iInf_le F).trans ?_
      refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (g:=fun _ => d)
        (fun t _ => ball_mem.mp (h _ (hg t)))).trans ?_
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe]
      exact Nat.pow_le_pow_right hd hb
    exact index_inf_le.trans (Nat.mul_le_mul hr
      (index_inf_le.trans (Nat.mul_le_mul (ball_mem.mp (h x hx)) hf)))
  · exact mem_centralizer_iff.mpr fun _ hu => mem_centralizer_singleton_iff.mp hu.2.1
  · intro t ht
    let z : S := ⟨t,ht⟩
    exact ⟨g z,hg z,mem_centralizer_iff.mpr fun _ hu =>
      mem_centralizer_singleton_iff.mp (Subgroup.mem_iInf.mp hu.2.2 z),hr' z⟩

omit [Fintype H] in
lemma two_of_le (h : A ≤ B) (ht : Two B) : Two A :=
  le_bot_iff.mp ((commutator_mono (commutator_mono h h) h).trans_eq ht)

lemma normal_trim (A : Subgroup H) : A.normalCore.index ≤ A.index.factorial := by
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  rw [normalCore_eq_ker,index_ker,index_eq_card,←Nat.card_perm]
  exact card_subgroup_dvd_card _

def coarse (b : ℕ) :=
  let d := (2*b)^(3*(2*b))
  ((2*b) * (d * d^d)).factorial

theorem elementary_two {b : ℕ} (hb : 0 < b) (hc : (b:ℝ)⁻¹ ≤ commProb H) :
    ∃ A : Subgroup H, A.Normal ∧ A.index ≤ coarse b ∧ Two A := by
  obtain ⟨A,ha,hm⟩ := pack (by positivity) (many hb hc)
  obtain ⟨B,hb,ht⟩ := cluster ha (by positivity) hm
  exact ⟨B.normalCore,inferInstance,(normal_trim B).trans (Nat.factorial_le hb),
    two_of_le B.normalCore_le ht⟩

end CommutingGraph
