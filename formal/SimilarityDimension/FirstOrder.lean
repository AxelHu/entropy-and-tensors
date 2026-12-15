import SimilarityDimension.CompactRotations

/-! First-order comparisons for orthogonal maps; no coordinates or exponential series. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def depart (g : Spin E) : Op E := mat g - 1

@[simp] lemma depart_one : depart (1 : Spin E) = 0 := sub_self _
lemma depart_norm (g : Spin E) : ‖depart g‖ = dist g 1 := (spin_dist g 1).symm
@[simp] lemma depart_sub (g u : Spin E) : depart g - depart u = mat g - mat u :=
  sub_sub_sub_cancel_right _ _ _
@[fun_prop] lemma depart_cont : Continuous (depart (E:=E)) := mat_cont.sub continuous_const

lemma depart_mul (g u : Spin E) : depart (g*u) = depart g + mat g * depart u := by
  simp only [depart,mat_mul,mul_sub,mul_one]
  abel

lemma depart_mix (g u : Spin E) : depart (g*u) = depart g + depart u + depart g * depart u := by
  rw [depart_mul,show depart g * depart u = mat g * depart u - depart u by
    rw [depart,sub_mul,one_mul]]
  abel

lemma depart_bound (g u : Spin E) : ‖depart (g*u)‖ ≤ ‖depart g‖ + ‖depart u‖ := by
  rw [depart_mul]
  exact (norm_add_le _ _).trans_eq (by rw [mat_mul_op])

lemma depart_pow (g : Spin E) (n : ℕ) : ‖depart (g^n)‖ ≤ n*‖depart g‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (depart_bound _ _).trans (add_le_add ih le_rfl)

lemma retract (g : Spin E) (t : ℝ) (X : Op E) (ht : 0 ≤ t) :
    ‖depart g‖ ≤ ‖depart g - t • X‖ + t * ‖X‖ := by
  simpa only [norm_smul,Real.norm_of_nonneg ht] using norm_le_norm_sub_add (depart g) (t • X)

lemma first_mix (g u : Spin E) (X Y : Op E) :
    ‖depart (g*u) - (X+Y)‖ ≤
      ‖depart g - X‖ + ‖depart u - Y‖ + ‖depart g‖ * ‖depart u‖ := by
  rw [depart_mix,show depart g + depart u + depart g * depart u - (X+Y) =
      depart g-X+(depart u-Y)+depart g*depart u by abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul_le _ _))

lemma powers_error (g : Spin E) (X : Op E) (n : ℕ) :
    ‖depart (g^n) - n • X‖ ≤ n * ‖depart g-X‖ + (n*‖depart g‖)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,add_smul,one_smul,Nat.cast_succ]
    refine (first_mix _ _ _ _).trans ?_
    linarith only [ih,mul_le_mul_of_nonneg_right (depart_pow g n) (norm_nonneg (depart g)),
      sq_nonneg ‖depart g‖,show 0 ≤ (n:ℝ)*‖depart g‖^2 by positivity]

lemma commute_error (g : Spin E) (X Y : Op E) (h : X * Y = Y * X) :
    ‖mat g*Y - Y*mat g‖ ≤ 2 * ‖depart g - X‖ * ‖Y‖ := by
  let A := depart g - X
  have hh : mat g*Y - Y*mat g = A*Y-Y*A := by
    simp only [A,depart,sub_mul,mul_sub,one_mul,mul_one,h]
    abel
  rw [hh]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
    (by unfold A;ring))

lemma commute_iter (g : Spin E) (Y : Op E) (n : ℕ) :
    ‖mat (g^n)*Y - Y*mat (g^n)‖ ≤ n * ‖mat g*Y - Y*mat g‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mat_mul,Nat.cast_succ,add_mul,one_mul]
    rw [show mat (g^n)*mat g*Y-Y*(mat (g^n)*mat g) =
      (mat (g^n)*Y-Y*mat (g^n))*mat g+mat (g^n)*(mat g*Y-Y*mat g) by
        simp only [sub_mul,mul_sub,mul_assoc];abel]
    refine (norm_add_le _ _).trans ?_
    rw [mat_mul_op,op_mul_mat]
    exact add_le_add ih le_rfl

end SimilarityDimension
