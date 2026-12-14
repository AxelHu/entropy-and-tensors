import SliceDescent.Low
import Mathlib.Algebra.CharP.Two

/-! The parity tensor in characteristic two admits a low-subset
decomposition; the same computation as the Boolean group-algebra bound. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {I : Type*} [DecidableEq I] [Fintype I]

def bit (L : Type*) [Field L] (A : Finset I) (j : I) : L :=
  if j ∈ A then 1 else 0

def choice (L : Type*) [Field L] (a : Fin 3 → Finset I) (j : I)
    (u : Option (Fin 3)) : L := Option.elim u 1 fun i => bit L (a i) j

def contains (L : Type*) [Field L] (s A : Finset I) : L :=
  ∏ j ∈ s, bit L A j

lemma factorize (a : Fin 3 → Finset I) (e : I → Option (Fin 3)) :
    ∏ j, choice L a j (e j) = ∏ i, contains L (picks e i) (a i) := by
  unfold contains picks
  simp_rw [prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  cases e j with
  | none => simp [choice]
  | some i => simp [choice]

variable [CharP L 2]

omit [Fintype I] in
lemma local_check (a : Fin 3 → Finset I) (j : I) :
    ∑ u : Option (Fin 3), choice L a j u =
      if (j ∈ a 2 ↔ j ∈ symmDiff (a 0) (a 1)) then 1 else 0 := by
  rw [Fintype.sum_option,Fin.sum_univ_three]
  by_cases h₀ : j ∈ a 0 <;> by_cases h₁ : j ∈ a 1 <;> by_cases h₂ : j ∈ a 2 <;>
    simp [choice,bit,mem_symmDiff,h₀,h₁,h₂,CharTwo.add_self_eq_zero]

theorem parity (a : Fin 3 → Finset I) :
    (if a 2 = symmDiff (a 0) (a 1) then (1:L) else 0) =
      ∑ e : I → Option (Fin 3), ∏ i, contains L (picks e i) (a i) := by
  simp_rw [← factorize]
  rw [← Fintype.prod_sum]
  simp_rw [local_check]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [Finset.ext_iff] at h
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm

end
end SliceDescent
