import LayerTree.Rank
import TwinFiltration.General

/-! Bounds for the p-rank of a quotient using finite independent
coset tests. The cost parameter is total rank at one prime at a time. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion BiasCompression Filter
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def Narrow (p : ℕ) (U : Submodule ℤ A) (r : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ f : Fin n → A, (∀ i, p • f i ∈ U) →
    (∀ i j, f i - f j ∈ U → i = j) → Real.log n ≤ r*Real.log p

def Controlled (m : ℕ) (U : ∀ i, Submodule ℤ (X i)) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ι → ℝ, (∑ i, r i) ≤ m ∧ ∀ i, Narrow p (U i) (r i)

variable {H : Submodule ℤ A} {J : Submodule ℤ B} {r : ℝ}

lemma Narrow.pull (h : Narrow p H r) (f : B →ₗ[ℤ] A) : Narrow p (H.comap f) r := by
  intro n hn g hg hi
  exact h hn (fun i => f (g i))
    (fun i => by rw [←map_nsmul];exact hg i)
    (fun i j e => hi i j (by rw [Submodule.mem_comap,map_sub];exact e))

lemma Narrow.push (h : Narrow p H r) {f : A →ₗ[ℤ] B} (hf : Surjective f)
    (he : J.comap f = H) : Narrow p J r := by
  intro n hn g hg hi
  choose a ha using fun i => hf (g i)
  refine h hn a ?_ ?_
  · intro i
    rw [←he,Submodule.mem_comap,map_nsmul,ha];exact hg _
  intro i j k
  rw [←he,Submodule.mem_comap,map_sub,ha,ha] at k
  exact hi i j k

lemma Narrow.drop [Finite A] (hp : p.Prime) (h : Narrow p H r) : dropP p H ≤ r := by
  let D := depth p 1 H
  have a : Sized (H.comap D.subtype) (r*Real.log p) := by
    intro n hn g hi
    exact h hn (fun i => (g i).val)
      (fun i => by simpa only [pow_one] using (mem_depth.mp (g i).property)) hi
  have b := a.budget_le
  have he : vol (H.comap D.subtype) = vol H := by
    rw [vol_congr (Submodule.equivMapOfInjective D.subtype D.subtype_injective _).toEquiv,
      Submodule.map_comap_subtype,inf_eq_right.mpr (show H ≤ D from fun _ hx => H.nsmul_mem hx _)]
  rw [budget,he] at b
  rw [dropP,cod,cod,←sub_div,div_le_iff₀ (lg_pos hp)]
  unfold D at b
  linarith

lemma Narrow.cyclic (hp : p.Prime) (H : Submodule ℤ A)
    [Finite (A ⧸ H)] [IsAddCyclic (A ⧸ H)] : Narrow p H 1 := by
  classical
  intro n hn f ht hi
  letI := Fintype.ofFinite (A ⧸ H)
  let S := {z : A ⧸ H // p • z = 0}
  have hc : Nat.card S ≤ p := by
    unfold S
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact IsAddCyclic.card_nsmul_eq_zero_le hp.pos
  have h : ∀ i, p • H.mkQ (f i) = 0 := fun i => by
    rw [←map_nsmul];exact (Submodule.Quotient.mk_eq_zero H).mpr (ht i)
  let g := fun i => (⟨H.mkQ (f i),h i⟩ : S)
  have inj : Injective g := fun i j e =>
    hi i j ((Submodule.Quotient.eq H).mp (congrArg Subtype.val e))
  have c := (Nat.card_le_card_of_injective g inj).trans hc
  rw [Nat.card_fin] at c
  rw [one_mul];exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast c)

end
end LayerTree
