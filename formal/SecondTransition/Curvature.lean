import SecondTransition.Young

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

/-- The inflection remainder in a ratio variable. -/
def bow (h : ℕ) (u : ℝ) := 1-((h+1)-h*u)*u^h

lemma bow_next (h : ℕ) (u : ℝ) :
    bow (h+1) u = bow h u + (h+1)*(1-u)^2*u^h := by
  unfold bow
  rw [Nat.cast_succ,pow_succ]
  ring

lemma bow_lower (hh : 1 ≤ h) (hu : 0 ≤ u) : (1-u)^2 ≤ bow h u := by
  induction h,hh using Nat.le_induction with
  | base =>
    unfold bow
    rw [Nat.cast_one,pow_one]
    exact le_of_eq (by ring)
  | succ h _ ih =>
    rw [bow_next]
    exact le_add_of_le_of_nonneg ih (by positivity)

/-- w times the derivative of the revenue polynomial. -/
def station (h : ℕ) (β w : ℝ) :=
  (h:ℝ)*profit h β w - β*w*((h:ℝ)*w^h - (h-1))

variable {z : ℝ}

lemma station_identity (h : ℕ) (β z u : ℝ) :
    profit (h+1) β z - profit (h+1) β (z*u) =
    profit (h+1) β z*bow (h+1) u + β*(z*u)*bow h u +
      station (h+1) β z * ((1-u)*u^(h+1)) := by
  unfold station profit bow
  rw [Nat.cast_succ,mul_pow,pow_succ u]
  ring

/-- A uniform quadratic gap without differentiability or a local chart. -/
theorem profit_gap (hh : 2 ≤ h) (hβ : 0 ≤ β) (hz : 0 < z) (hz' : z ≤ 1)
    (hs : station h β z = 0) (hm : 0 ≤ profit h β z) (hw : 0 ≤ w) :
    profit h β z * (w-z)^2 ≤ profit h β z - profit h β w := by
  cases h with
  | zero => omega
  | succ h =>
    let v := w/z
    have hv : 0 ≤ v := div_nonneg hw hz.le
    have h0 : z*v=w := mul_div_cancel₀ _ hz.ne'
    have h1 := station_identity h β z v
    rw [hs,h0,zero_mul,add_zero] at h1
    have hl : (w-z)^2 ≤ bow (h+1) v := by
      apply le_trans _ (bow_lower (by omega : 1 ≤ h+1) hv)
      rw [←h0,show z*v-z = -(z*(1-v)) by ring,neg_sq,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hz.le hz')
    have hr := mul_nonneg (mul_nonneg hβ hw)
      ((sq_nonneg _).trans (bow_lower (by omega : 1 ≤ h) hv))
    exact (mul_le_mul_of_nonneg_left hl hm).trans (by linarith only [h1,hr])


end SecondTransition
end
