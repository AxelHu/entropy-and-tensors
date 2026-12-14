import SliceDescent.Radicals

/-! A vanishing box of cost at most three low-subset counts. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {I : Type*} [DecidableEq I] [Fintype I]

def zetaTest (s : I → L) (B : Finset I) : (Finset I → L) →ₗ[L] L where
  toFun x := ∑ A, contains L B A * rad s A * x A
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' r x := by simp [mul_sum,mul_left_comm]

variable {s : I → L} {t : I → K} [CharP L 2]

theorem extension_cubes (h : ∀ i, algebraMap K L (t i) = (s i)^2)
    (x : Fin 3 → Finset I → L) :
    extend L (cube t) x =
      ∑ e : I → Option (Fin 3), ∏ i, zetaTest s (picks e i) (x i) := by
  unfold extend
  simp_rw [Algebra.smul_def,expanded h,parity,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  change _ = ∏ i, ∑ A, contains L (picks e i) A * rad s A * x i A
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

theorem cube_drop (h : ∀ i, algebraMap K L (t i) = (s i)^2) :
    sr L (extend L (cube t)) ≤ 3 * (low I).card := by
  let f : (Finset I → L) →ₗ[L] (low I → L) :=
    LinearMap.pi fun u => zetaTest s u.val
  let B := fun _ : Fin 3 => LinearMap.ker f
  have hv : Vanish (extend L (cube t)) B := by
    intro x hx
    rw [extension_cubes h]
    apply sum_eq_zero
    intro e _
    obtain ⟨i,hi⟩ := short_slot e
    have he : f (x i) = 0 := hx i
    exact prod_eq_zero (mem_univ i) (congrFun he ⟨_,hi⟩)
  apply (sr_le hv).trans
  simp only [bill,B,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (by simpa [finrank_pi] using ker_cost f)

end
end SliceDescent
