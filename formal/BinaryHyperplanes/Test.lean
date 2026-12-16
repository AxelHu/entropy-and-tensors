import BinaryHyperplanes.Local
import BinaryHyperplanes.Discrepancy

/-! The determinant detects a nonzero radical exactly. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
variable {B : V →ₗ[K] V →ₗ[K] W} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional K V] [FiniteDimensional K W] [DecidableEq ι] in
theorem mul (B : V →ₗ[K] V →ₗ[K] W) (b : Basis ι K V) (c : Dual K W)
    (q : ι → K) (i : ι) :
    (pencil (table B b) c).mulVecLin q i = c (B (b i) (b.equivFun.symm q)) := by
  rw [Matrix.mulVecLin_apply,Basis.equivFun_symm_apply,map_sum,map_sum]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro j _
  rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem singular (s : ∀ x y, B x y = B y x) (b : Basis ι K V) (c : Dual K W) :
    (pencil (table B b) c).det = 0 ↔ ∃ x, x ≠ 0 ∧ ∀ t, c (B x t) = 0 := by
  let A := pencil (table B b) c
  have g : A.det ≠ 0 ↔ Injective A.mulVecLin := by
    rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
    rfl
  have gg : A.det = 0 ↔ ∃ q, A.mulVecLin q = 0 ∧ q ≠ 0 := by
    rw [injective_iff_map_eq_zero] at g
    have t := not_iff_not.mpr g
    push Not at t
    exact t
  rw [show (pencil (table B b) c).det = A.det from rfl,gg]
  constructor
  · rintro ⟨q,hq,nq⟩
    refine ⟨b.equivFun.symm q, (map_ne_zero_iff _ b.equivFun.symm.injective).mpr nq,?_⟩
    have h : c.comp (B (b.equivFun.symm q)) = 0 := by
      apply b.ext
      intro i
      rw [LinearMap.comp_apply,s,← mul]
      exact congrFun hq i
    exact fun t => LinearMap.congr_fun h t
  · rintro ⟨x,nx,hx⟩
    refine ⟨b.equivFun x,?_,(map_ne_zero_iff _ b.equivFun.injective).mpr nx⟩
    ext i
    unfold A
    rw [mul,LinearEquiv.symm_apply_apply,s,hx]
    rfl
end BinaryHyperplanes
