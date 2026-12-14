import SliceDescent.Parity
import Mathlib.Tactic.FinCases

/-! A trilinear tensor over K that becomes diagonal rescalings of the parity
tensor upon adjoining square roots. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {I : Type*} [DecidableEq I] [Fintype I]

def rad (s : I → L) (A : Finset I) := ∏ i ∈ A, s i

def cube (t : I → K) (a : Fin 3 → Finset I) : K :=
  if a 2 = symmDiff (a 0) (a 1) then rad t (a 0 ∪ a 1) else 0

variable {s : I → L} {t : I → K}

omit [Fintype I] [DecidableEq I] in
lemma squared (h : ∀ i, algebraMap K L (t i) = (s i)^2) (A : Finset I) :
    algebraMap K L (rad t A) = (rad s A)^2 := by
  simp only [rad,map_prod,h,prod_pow]

omit [Fintype I] in
lemma join_square (A B : Finset I) :
    (rad s (A ∪ B))^2 = rad s A * rad s B * rad s (symmDiff A B) := by
  have he : (A ∩ B) ∪ symmDiff A B = A ∪ B := by
    ext j
    simp only [mem_union,mem_inter,mem_symmDiff]
    tauto
  have hd : Disjoint (A ∩ B) (symmDiff A B) := by
    rw [disjoint_left]
    intro x h h'
    rw [mem_symmDiff] at h'
    rw [mem_inter] at h
    tauto
  unfold rad
  rw [sq,← prod_union_inter (s₁ := A) (s₂ := B),mul_assoc,← prod_union hd,he]

omit [Fintype I] in
lemma expanded (h : ∀ i, algebraMap K L (t i) = (s i)^2) (a : Fin 3 → Finset I) :
    algebraMap K L (cube t a) =
      (if a 2 = symmDiff (a 0) (a 1) then 1 else 0) * ∏ i, rad s (a i) := by
  unfold cube
  split
  · rename_i he
    rw [squared h,join_square,Fin.prod_univ_three,he,one_mul]
  · rw [map_zero,zero_mul]

def triple (J : Type*) : (J × J × J) ≃ (Fin 3 → J) where
  toFun v := ![v.1,v.2.1,v.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

lemma sum_triple {J R : Type*} [Fintype J] [AddCommMonoid R] (f : (Fin 3 → J) → R) :
    ∑ a, f a = ∑ A, ∑ B, ∑ C, f ![A,B,C] := by
  rw [← (triple J).sum_comp f,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

end
end SliceDescent
