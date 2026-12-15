import SecondTransition.Critical

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {L a θ : ℝ} {z : ℕ → ℝ}

def observed (z : ℕ → ℝ) (δ : ℝ) (i : ℕ) :=
  z i - P.x i - P.e i*max 0 (1-P.balance i-δ)

def mass (z : ℕ → ℝ) (i : ℕ) := min (P.x i) (1-z i)

lemma exposure_nonneg (h : ℕ) {i : ℕ} (hi : i ∈ I) : 0 ≤ P.exposure h i := by
  have h0 := P.w0 i hi
  have h1 := terms_ge h0 (P.wx i hi) (P.x1 hi) h
  have h2 := pow_le_one₀ h0 (P.w1 hi) (n := h)
  have h3 : P.e i ≤ 1-P.x i := by linarith [P.d0 i hi,P.total i hi]
  have hv := mul_le_mul_of_nonneg_left (add_le_add h2 h1) (sub_nonneg.mpr (P.x1 hi))
  have ht := mul_le_mul_of_nonneg_right h3
    (show 0 ≤ (h+1:ℝ)*P.w i^h by positivity)
  apply le_min (P.x0 hi)
  unfold ranked
  linarith only [hv,ht,terms_geom (P.x i) h]

lemma transfer_margin (hL : 0 ≤ L) (hL' : L ≤ 1) (ha : 0 ≤ a)
    (hz : ∀ i ∈ I, z i ≤ ranked h (P.w i) (P.x i) (P.e i) + a*P.x i)
    (hc : (∑ i ∈ I, P.actual h δ i) + L*(∑ i ∈ I, P.exposure h i)
      ≤ 4*δ*∑ i ∈ I, P.x i) :
    (∑ i ∈ I, P.observed z δ i) + L*(∑ i ∈ I, P.mass z i) ≤
      (4*δ+a)*∑ i ∈ I, P.x i := by
  have ht : ∀ i ∈ I, P.observed z δ i + L*P.mass z i ≤
      P.actual h δ i + L*P.exposure h i + a*P.x i := by
    intro i hi
    have hu := shift_actual (x := P.x i) hL hL' (mul_nonneg ha (P.x0 hi)) (hz i hi)
    unfold observed actual mass exposure
    linarith only [hu]
  have hs := sum_le_sum ht
  simp only [sum_add_distrib,←mul_sum] at hs
  linarith only [hs,hc]

lemma residual_bound (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hz : ∀ i ∈ I, z i ≤ 1-θ) :
    θ * (∑ i ∈ I, P.x i) ≤ ∑ i ∈ I, P.mass z i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  apply le_min (mul_le_of_le_one_left (P.x0 hi) hθ')
  exact (mul_le_of_le_one_right hθ (P.x1 hi)).trans (by linarith [hz i hi])

end Profile

/-- Tolerates both a multiplicative error in each rank label and
an additive error in the running balance. In particular, the saving
coefficient is independent of the eventual deletion threshold θ. -/
theorem backbone_margin (hh : 2 ≤ h) (hβ : 0 ≤ β) (hb : β < critical h) :
    ∃ L : ℝ, 0 < L ∧ ∀ {I : Finset ℕ} (P : Profile I), P.time ≤ β →
      ∀ (θ δ a m : ℝ) (z : ℕ → ℝ), 0 ≤ θ → θ ≤ 1 → 0 ≤ δ → 0 ≤ a →
      (∀ i ∈ I, z i ≤ 1-θ) →
      (∀ i ∈ I, z i ≤ ranked h (P.w i) (P.x i) (P.e i)+a*P.x i) →
      4*δ+a+m ≤ L*θ →
      (∑ i ∈ I, P.observed z δ i) + m*(∑ i ∈ I, P.x i) ≤ -L*(∑ i ∈ I, P.mass z i) := by
  obtain ⟨L,hL,hc⟩ := critical_margin hh hβ hb
  let l := min L 1
  have hl : 0 < l := lt_min hL zero_lt_one
  refine ⟨l/2,by positivity,?_⟩
  intro I P ht θ δ a m z hθ hθ' hδ ha hz hr hm
  have h₀ := P.residual_bound hθ hθ' hz
  have h₁ : 0 ≤ ∑ i ∈ I, P.x i := sum_nonneg (fun _ hi => P.x0 hi)
  have h₂ : 0 ≤ ∑ i ∈ I, P.exposure h i := sum_nonneg fun _ hi => P.exposure_nonneg h hi
  have h₃ := P.transfer_margin (δ := δ) hl.le (min_le_right ..) ha hr
    (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_left L 1) h₂)) (hc P ht δ hδ))
  linarith only [h₃,mul_le_mul_of_nonneg_right hm h₁,mul_le_mul_of_nonneg_left h₀ hl.le]


end SecondTransition
end
