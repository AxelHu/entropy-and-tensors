import SlidingPencil.Glue

/-! Invert the dyadic threshold with no unspecified asymptotic constant. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def radius (x : ℝ) := (x * (1 + Real.log x / Real.log 2)^2) ^ (1/3:ℝ)

lemma radius_pos {x : ℝ} (hx : 1 ≤ x) : 0 ≤ radius x :=
  Real.rpow_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) _

lemma radius_mono {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) : radius x ≤ radius y := by
  have lx := Real.log_nonneg hx
  have l₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have px : 0 < x := by linarith
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact mul_le_mul h (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (div_le_div_of_nonneg_right (Real.log_le_log px h) l₂.le)) _) (by positivity) (by linarith)

lemma threshold_choice {x : ℝ} (hx : 1 ≤ x) :
    ∃ n : ℕ, x ≤ 2^(3*n)*(n+1) ∧ (2:ℝ)^n*(n+1) ≤ 4 * radius x := by
  classical
  have ex : ∃ n : ℕ, x ≤ 2^(3*n)*(n+1) := by
    obtain ⟨n,_,h⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
    exact ⟨n+1,h.le.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show n+1 ≤ 3*(n+1) by omega)).trans
        (le_mul_of_one_le_right (by positivity) (by norm_num; positivity)))⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  have lx := Real.log_nonneg hx
  have l₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have px : 0 < x := by linarith
  have hr := radius_pos hx
  apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow (4:ℝ),radius,← Real.rpow_mul_natCast (by positivity)]
  norm_num only [Nat.cast_ofNat,show (1/3:ℝ)*3=1 by norm_num,Real.rpow_one]
  cases he : Nat.find ex with
  | zero =>
    have h₁ : 1 ≤ 1 + Real.log x / Real.log 2 := le_add_of_nonneg_right (by positivity)
    have h₂ := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ (n:=2) h₁)
    norm_num;linarith
  | succ n =>
    have h : (2:ℝ)^(3*n)*(n+1) ≤ x :=
      le_of_not_ge (Nat.find_min ex (show n < Nat.find ex by omega))
    have hl : (2:ℝ)^n ≤ x :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n ≤ 3*n by omega)).trans
        ((le_mul_of_one_le_right (by positivity) (by linarith : (1:ℝ) ≤ n+1)).trans h)
    have hlog := Real.log_le_log (by positivity) hl
    rw [Real.log_pow] at hlog
    have hu : (n:ℝ)+1 ≤ 1 + Real.log x / Real.log 2 := by
      linarith [(le_div_iff₀ l₂).mpr hlog]
    have hh := mul_le_mul h (pow_le_pow_left₀ (by positivity) hu 2) (by positivity) px.le
    rw [mul_pow,pow_succ (2:ℝ) n,mul_pow,←pow_mul,Nat.mul_comm n 3,Nat.cast_succ]
    have he' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : (n:ℝ)+1+1 ≤ 2*(n+1)) 3)
        (by positivity : 0 ≤ (2:ℝ)^(3*n)*2^3)
    linarith

def price (s : ℝ) := 2560 * radius (max 1 (s / Real.log 2)) * s

lemma price_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : price s ≤ price t := by
  have l₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (radius_mono (le_max_left _ _) (max_le_max le_rfl (div_le_div_of_nonneg_right h l₂.le)))
    (by norm_num)) h hs (mul_nonneg (by norm_num) (radius_pos (le_max_left _ _)))

end
end SlidingPencil
