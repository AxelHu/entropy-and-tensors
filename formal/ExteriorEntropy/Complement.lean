import ExteriorEntropy.Finite
import NullWindow.Spaces

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V] [Finite K]

/-- Count by *codimension* in the span instead of by dimension. The
additive loss is w-r, so it costs only a factor 1+1/r, even for pairs. -/
lemma count_complement (hs : uniform s r) (hne : s.Nonempty) :
    s.card ≤ Nat.card K ^ ((width s-r)*(r+1)) := by
  have hw := width_at_least hs hne
  let Z := (common s).dualAnnihilator
  let f : s → Submodule K (Dual K V) := fun H => H.val.dualAnnihilator
  have hf : Injective f := by
    intro A B he
    exact Subtype.ext (le_antisymm (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp he.ge)
      (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp he.le))
  have hz : ∀ H, f H ≤ Z := fun H =>
    Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (common_le H.property)
  have hd (H : s) : cod (f H) = width s-r + cod Z := by
    unfold f Z width
    rw [annihilator_cod,annihilator_cod]
    have h1 := cod_add (common s)
    have h2 := cod_add H.val
    rw [hs H.val H.property] at h2
    unfold width at hw
    omega
  have hr : finrank K Z = width s := by
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (common s)
    have h2 := cod_add (common s)
    unfold Z width
    omega
  have hh := subspace_bound f hf hz hd
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,hr] at hh
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.card_pos (α := K)) ((width s-r)*(width s-r)))
  rw [←pow_add,show (width s-r)*(r+1)+(width s-r)*(width s-r)
      = width s*(width s-r)+(width s-r) by
    linarith only [congrArg (fun x => x*(width s-r)) (Nat.sub_add_cancel hw)]]
  exact hh

end ExteriorEntropy
end
