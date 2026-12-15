import PlanarStar.Primitive
open Real Function Finset
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 1200000

lemma period_residual (t a : ℝ) :
    Periodic (fun b => residual t a b) (2*π) := by
  intro b
  dsimp [residual,chord,projK]
  rw [show a - (b+2*π) = (a-b)-2*π by ring, cos_sub_two_pi,
      show ((a-b)-2*π)/2 = (a-b)/2-π by ring,sin_sub_pi,abs_neg]

lemma shift_modes (t a u v w : ℝ) :
    (∫ y in (0:ℝ)..2*π, residual t a y * (u+v*cos y+w*sin y)) =
      2*π*(1-t)*((2-C)*u+(C/3)*(v*cos a+w*sin a)) := by
  let f := fun y => residual t a y * (u+v*cos y+w*sin y)
  have hp : Periodic f (2*π) := by
    intro y
    unfold f
    rw [show residual t a (y+2*π) = residual t a y from period_residual t a y,
        cos_add_two_pi,sin_add_two_pi]
  have eq : (∫ y in (0:ℝ)..2*π, f y) = ∫ x in (0:ℝ)..2*π, f (x+a) := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add,add_comm a (2*π)] using hp.intervalIntegral_add_eq 0 a
  change (∫ y in (0:ℝ)..2*π, f y) = _
  rw [eq,← first_modes t u (v*cos a+w*sin a) (-v*sin a+w*cos a)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by positivity : 0 ≤ 2*π)]
  intro x hx
  rw [Set.mem_Icc] at hx
  dsimp only [f]
  rw [residual_comm,residual,chord,projK,add_sub_cancel_right,
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])),
      cos_add,sin_add,k0]
  ring

variable {ι : Type*} [Fintype ι]

def col (x a : ι → ℝ) (t y : ℝ) := ∑ i, a i*residual t (x i) y
lemma col_modes (x a : ι → ℝ) (t u v w : ℝ) :
    (∫ y in (0:ℝ)..2*π, col x a t y * (u+v*cos y+w*sin y)) =
      2*π*(1-t)*((2-C)*u*(∑ i,a i)+(C/3)*
         (v*(∑ i, a i*cos (x i))+w*(∑ i,a i*sin (x i)))) := by
  let f := fun i y => a i*(residual t (x i) y * (u+v*cos y+w*sin y))
  have hf (i) : Continuous (f i) := by unfold f residual projK chord; fun_prop
  simp only [col,sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finset_sum (f:=f) (fun i _ => (hf i).intervalIntegrable _ _)]
  unfold f
  simp_rw [intervalIntegral.integral_const_mul,shift_modes]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

end PlanarStar
