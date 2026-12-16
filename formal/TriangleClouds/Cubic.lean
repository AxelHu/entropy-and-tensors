import TriangleClouds.Maps

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

/-! The norm of a cubic integer, and a positive form for the conjugate pair. -/

structure Root (p : ℝ) : Prop where
  lo : 7 / 4 < p
  hi : p < 9 / 5
  cubic : p^3 - 2*p - 2 = 0

lemma has_root : ∃ p : ℝ, Root p := by
  let f := fun x : ℝ => x^3 - 2*x - 2
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc
    (show (7/4:ℝ) ≤ 9/5 by norm_num)
    (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn)
    (show (0:ℝ) ∈ Set.Icc (f (7/4)) (f (9/5)) by norm_num [f])
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,he⟩
  · intro h
    rw [← h] at he
    norm_num [f] at he
  · intro h
    rw [h] at he
    norm_num [f] at he

def rad (p : ℝ) := Real.sqrt (p^2-2)
def cost (p : ℝ) := (rad p - 1)⁻¹

def Q (p a b c : ℝ) := a^2-p*a*b+(4-p^2)*a*c+(p^2-2)*b^2 -
  p*(p^2-2)*b*c+(p^2-2)^2*c^2

def N₃ (a b c : ℤ) := a^3+2*(2*a^2*c-a*b^2-3*a*b*c+2*a*c^2+b^3-2*b*c^2+2*c^3)

variable {p : ℝ} (hp : Root p)

include hp

lemma Root.one : 1 < p := by linarith [hp.lo]
lemma Root.pos : 0 < p := by linarith [hp.lo]
lemma Root.square : 3 < p^2 := by nlinarith [hp.lo]
lemma Root.rad_sq : rad p ^ 2 = p^2 - 2 := Real.sq_sqrt (by linarith [hp.square])
lemma Root.rad_gt : 1 < rad p := by
  have : 0 ≤ rad p := Real.sqrt_nonneg _
  nlinarith [hp.rad_sq,hp.square]
lemma Root.rad_mul : p * rad p^2 = 2 := by
  rw [hp.rad_sq]
  linear_combination hp.cubic
lemma Root.cost_pos : 0 < cost p := inv_pos.mpr (sub_pos.mpr hp.rad_gt)
lemma Root.cost_rad : rad p * cost p = cost p + 1 := by
  have e : (rad p-1)*cost p = 1 := mul_inv_cancel₀ (sub_pos.mpr hp.rad_gt).ne'
  linarith

lemma norm_formula (a b c : ℤ) :
    (a+(b:ℝ)*p+c*p^2)*Q p a b c = N₃ a b c := by
  unfold N₃ Q
  push_cast
  linear_combination (-3*a*b*c + b^3 - 2*b*c^2 + c^3*p^3 - 2*c^3*p + 2*c^3) * hp.cubic

lemma conj_form (a b c : ℝ) :
    (2*a-p*b+(4-p^2)*c)^2 ≤ 4 * Q p a b c := by
  have e : 4 * Q p a b c - (2*a-p*b+(4-p^2)*c)^2 =
      (3*p^2-8)*(b-p*c)^2 := by unfold Q; ring
  linarith [mul_nonneg (by linarith [hp.square] : 0 ≤ 3*p^2-8) (sq_nonneg (b-p*c))]

lemma advance (a b c : ℝ) :
    Q p (2*c) (a+2*c) b = rad p^2 * Q p a b c := by
  rw [hp.rad_sq]
  unfold Q
  linear_combination (b*c*p^2 - 4*b*c - c^2*p^3 - 2*c^2 + p*(a*c+4*c^2)) * hp.cubic

lemma growth {a b c M d : ℝ} (h : Q p a b c ≤ M^2)
    (hM : 0 ≤ M) (hd : |d| ≤ 1) : Q p (2*c+d) (a+2*c) b ≤ (rad p*M+1)^2 := by
  have e := advance hp a b c
  have u := mul_le_mul_of_nonneg_left h (sq_nonneg (rad p))
  rw [←e,←mul_pow] at u
  have v := (conj_form hp (2*c) (a+2*c) b).trans (mul_le_mul_of_nonneg_left u (by norm_num))
  let F := 2*(2*c)-p*(a+2*c)+(4-p^2)*b
  have w : |F| ≤ 2*(rad p*M) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by have := hp.rad_gt; positivity),sq_abs]
    unfold F
    linarith
  have h₁ : d*F ≤ 2*(rad p*M) := calc
    _ ≤ |d*F| := le_abs_self _
    _ ≤ _ := by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans w
  have h₂ : d^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg d) hd 2
  unfold F at h₁
  unfold Q at u ⊢
  linarith

end TriangleClouds
