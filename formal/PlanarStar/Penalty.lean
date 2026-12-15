import PlanarStar.Rotation
import PlanarStar.Estimate

open Real Finset
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 1050000
variable {ι : Type} [Fintype ι]

lemma gram_concentration (x m : ι → ℝ) (hp : ∀ i,0 ≤ m i)
    (hb : Balanced x m) (ht : ∑ i,m i=1) :
    concentration m ^ 2 ≤ C * gram K x m := by
  let u := concentration m/C
  let t := 2*arctan u
  have hz := shift_compare x m hb ht 0
  simp only [mul_zero,add_zero,← gram_potential] at hz
  have h₁ := (shift_lower x m hp t).trans (shift_upper x m hb ht t)
  have h₂ : 0 < 1+u^2 := by positivity
  have hc : cos t * (1+u^2) = 1-u^2 := by
    rw [show t=2*arctan u from rfl,cos_two_mul',cos_arctan,sin_arctan]
    field_simp
    rw [sq_sqrt h₂.le]
  have hs : sin t * (1+u^2) = 2*u := by
    rw [show t=2*arctan u from rfl,sin_two_mul,cos_arctan,sin_arctan]
    field_simp
    rw [sq_sqrt h₂.le]
  have h₃ : (1-u^2)*(C-gram K x m)+4*u*concentration m ≤
      (C+gram K x m)*(1+u^2) := by
    rw [←hc,show C-gram K x m=shiftedCost x m 0 by linarith]
    linear_combination (1+u^2)*h₁ - (2*concentration m)*hs
  have hp' := C_pos
  have he : u*C=concentration m := div_mul_cancel₀ _ hp'.ne'
  rw [←he] at h₃ ⊢
  linear_combination (C/2)*h₃

lemma L_gap : 1/2000 ≤ C-L := by
  rw [le_sub_iff_add_le,C,L,le_div_iff₀ pi_pos]
  linarith [pi_lt_d6]

lemma K_bound (x y) : |K x y| ≤ 1/2 := by
  have he : K x y = C/3 - chord x y + C/3 * chord x y^2 := by
    rw [K,chord_sq]; ring
  obtain ⟨h₁,h₂⟩ := chord_bounds x y
  obtain ⟨h₃,h₄⟩ := C_bounds
  rw [he,abs_le]
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr h₃.le) (sq_nonneg (chord x y)),
      sq_nonneg (5*chord x y - 6)]
  · linarith [mul_nonneg (sub_nonneg.mpr h₄.le) (sq_nonneg (chord x y)),
      mul_nonneg h₁ (sub_nonneg.mpr h₂)]

lemma average_bound (m g : ι → ℝ) (hp : ∀ i, 0 ≤ m i)
    (ht : ∑ i,m i=1) (u : ℝ) (h : ∀ i, |g i| ≤ u) :
    |∑ i, m i*g i| ≤ u := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i,m i*u := sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = _ := by rw [←sum_mul,ht,one_mul]

namespace Plan
variable (P : Plan ι)

lemma D_lower : concentration P.μ ^ 2 ≤ C * (P.D-2*(P.M-C)) := by
  have he : P.D+P.U = 2*gram K P.x P.μ + 2*gram K P.x P.ν := by
    simp only [D,U,a,b,gram,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  have hh : gram K P.x P.μ ≤ P.D-2*(P.M-C) := by
    linarith [P.mass_gap,gram_K_nonneg P.x P.ν]
  exact (gram_concentration _ _ P.pm P.hb P.tm).trans
    (mul_le_mul_of_nonneg_left hh C_pos.le)

lemma amp_bound (i : ι) : (amp (P.f i))^2 ≤ 3 := by
  have h₁ := average_bound P.μ (fun j => K (P.x i) (P.x j)) P.pm P.tm
    (1/2) (fun _ => K_bound _ _)
  have h₂ := average_bound P.ν (fun j => K (P.x i) (P.x j)) P.pn P.tn
    (1/2) (fun _ => K_bound _ _)
  have h₃ := average_bound P.ν (fun j => cos (P.x i-P.x j)) P.pn P.tn
    1 (fun _ => abs_cos_le_one _)
  have hz : |P.s i| ≤ 1 := by
    rw [P.eval_cos,abs_mul,abs_neg,abs_of_pos (show 0 < 2*C/3 by have := C_pos;positivity)]
    exact mul_le_one₀ (by linarith [C_bounds.2]) (abs_nonneg _) h₃
  rw [abs_le] at h₁ h₂ hz
  have hb : |amp (P.f i)| ≤ 5/3 := by
    simp only [amp,f,field,show dot P.z (P.x i)=P.s i from rfl,potential,a,
      sub_mul,sum_sub_distrib,abs_le]
    constructor <;> linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hh;linarith

lemma total_amp : (∑ i,P.μ i*(amp (P.f i))^2) ≤ 3 := by
  calc
    _ ≤ ∑ i,P.μ i*3 := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (P.amp_bound i) (P.pm i)
    _ = 3 := by rw [←sum_mul,P.tm,one_mul]

end Plan
end PlanarStar
