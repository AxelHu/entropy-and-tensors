import SlopeClouds.Fine
import SlopeClouds.Wide

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def scales (θ R : ℝ) := R / R^(1/θ)

def excess (θ : ℝ) := θ / (6*(1-θ))
def lower (θ : ℝ) := min 1 ((1 + excess θ)/2)
def rate (θ : ℝ) := 6*(1/θ-1)

variable {θ v R : ℝ} {p j : ℕ}
lemma rate_pos (hθ : θ ∈ Set.Ioo (0:ℝ) 1) : 0 < rate θ :=
  mul_pos (by norm_num) (sub_pos.mpr ((one_lt_div hθ.1).mpr hθ.2))
lemma excess_pos (hθ : θ ∈ Set.Ioo (0:ℝ) 1) : 0 < excess θ :=
  div_pos hθ.1 (mul_pos (by norm_num) (sub_pos.mpr hθ.2))
lemma rate_excess (hθ : θ ∈ Set.Ioo (0:ℝ) 1) : rate θ * excess θ = 1 := by
  have hn := hθ.1.ne'
  have hm := (sub_pos.mpr hθ.2).ne'
  unfold rate excess
  field_simp
lemma lower_gt (hθ : θ ∈ Set.Ioo (0:ℝ) 1) : 1/2 < lower θ := by
  rw [lower,lt_min_iff]
  constructor <;> linarith [excess_pos hθ]

lemma scale_law (θ : ℝ) (p : ℕ) :
    scales θ (q (6*p)) = ((4:ℝ)^p)^(rate θ) := by
  have e : q (6*p) = ((4:ℝ)^p)⁻¹ ^ (6:ℕ) := by
    unfold q
    rw [mul_comm,pow_mul,inv_pow]
  rw [scales,e,←Real.rpow_natCast_mul (by positivity),Real.inv_rpow (by positivity),
    inv_pow,div_eq_mul_inv,inv_inv,mul_comm,←div_eq_mul_inv,←Real.rpow_natCast ((4:ℝ)^p) 6,
    ←Real.rpow_sub (by positivity),rate]
  congr 1
  push_cast
  ring

lemma scale_excess (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (p : ℕ) :
    (scales θ (q (6*p)))^(excess θ) = (4:ℝ)^p := by
  rw [scale_law,←Real.rpow_mul (by positivity),rate_excess hθ,Real.rpow_one]

lemma scale_diverges (hθ : θ ∈ Set.Ioo (0:ℝ) 1) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℕ => scales θ (q (6*p))^a) atTop atTop := by
  have hc : (1:ℝ) < 4^(rate θ * a) :=
    Real.one_lt_rpow (by norm_num) (mul_pos (rate_pos hθ) ha)
  have e (p : ℕ) : scales θ (q (6*p))^a = ((4:ℝ)^(rate θ*a))^p := by
    rw [scale_law,←Real.rpow_mul (by positivity),
      ←Real.rpow_natCast_mul (by norm_num),mul_comm (p:ℝ),Real.rpow_mul_natCast (by norm_num)]
  simp_rw [e]
  exact tendsto_pow_atTop_atTop_of_one_lt hc

lemma fine_le (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (hR : 0 < R) (h : R ≤ 1) :
    R^(1/θ) ≤ R := by
  simpa using Real.rpow_le_rpow_of_exponent_ge hR h
    (show 1 ≤ 1/θ from (one_le_div hθ.1).mpr hθ.2.le)

lemma lower_cover (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (hp : 3 ≤ p) (hj : apt v p j) :
    (scales θ (q (6*p)))^(lower θ) ≤
      192*(N (imageAt v ∩ closedBall (center v p j) (q (6*p))) (q (6*p)^(1/θ)):ℝ) := by
  have hu := Real.rpow_pos_of_pos (q_pos (6*p)) (1/θ)
  have hl := fine_le hθ (q_pos (6*p)) (q_le_one (6*p))
  have h1 : 1 ≤ scales θ (q (6*p)) := (one_le_div hu).mpr hl
  have hx := zero_lt_one.trans_le h1
  rcases le_total (q (7*p)) (2*q (6*p)^(1/θ)) with he|he
  · apply le_trans (Real.rpow_le_rpow_of_exponent_le h1
      (show lower θ ≤ 1 from min_le_left _ _))
    rw [Real.rpow_one]
    exact packet_coarse hp hj hu he
  · have hh := packet_fine hp hj hu he
    apply le_trans (Real.rpow_le_rpow_of_exponent_le h1
      (show lower θ ≤ (1+excess θ)/2 from min_le_right _ _))
    rw [←sq_le_sq₀ (by positivity) (by positivity),
      ← Real.rpow_mul_natCast hx.le]
    rw [show (1+excess θ)/2*((2:ℕ):ℝ) = excess θ + 1 by push_cast;ring,
      Real.rpow_add hx,Real.rpow_one,scale_excess hθ]
    exact hh

end SlopeClouds
