import PolygonStar.Improvement
import PolygonStar.Observer

/-! Average the two-point test. Its extra cost is at most
(5/2)(4/π−Cₙ)(D+Z), strictly inside the contact rebate for n ≥ 4. -/
open Real Finset PolygonStar
noncomputable section
namespace PlanarStar.Plan
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] (P : Plan ι)

lemma mean_delta : P.mean (fun i j => P.f j-P.f i) ≤ P.D+4/5*P.Z := by
  have hm := P.mean_tilt
  rw [mean_mul,mean_sub,mean_left,mean_right] at hm
  rw [mean_sub,mean_right,mean_left]
  refine le_of_mul_le_mul_left ?_ C_pos
  linarith only [hm,mul_le_mul_of_nonneg_right C_bounds.1.le P.Z0]

variable {n : ℕ} (hu : ∀ i, P.μ i = 1/n)
include hu

lemma mass_zero (hn : 0 < n) : ∑ i,cos (P.x i)=0 ∧ ∑ i,sin (P.x i)=0 := by
  have h := P.hb
  simp only [Balanced,hu,←mul_sum] at h
  have hp : 0 < 1/(n:ℝ) := by positivity
  exact ⟨(mul_eq_zero.mp h.1).resolve_left hp.ne',(mul_eq_zero.mp h.2).resolve_left hp.ne'⟩

lemma mean_contact :
    1/(n:ℝ)*(7/10*(P.D+P.Z)) ≤ P.mean (fun i j => test P.x P.a P.z (P.x i) (P.x j)) := by
  rw [← P.mean_const (1/(n:ℝ)*(7/10*(P.D+P.Z))),P.mean_right]
  apply sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_left _ (P.pn j)
  rw [← hu j]
  exact Contact.balanced P.x P.μ P.a P.z j P.pm P.hb

theorem exhaust (hc : Fintype.card ι = n) (hn : 4 ≤ n) (h : sharp n ≤ P.M)
    (hh : sharp n * (∑ i, P.μ i*(amp (P.f i))^2) ≤
      P.mean (fun i j => bound (P.l i j) (P.f i) (P.f j))) : P.D+P.Z=0 := by
  have hn₀ : 0 < n := by omega
  have hn₃ : 3 ≤ n := by omega
  obtain ⟨hx,hy⟩ := P.mass_zero hu hn₀
  have h₁ : P.mean P.strip = 0 := by
    unfold strip;rw [mean_sub,mean_strip,sub_self]
  have he := P.mean_mono (P.improved hc hn₃ hx hy)
  rw [mean_add,mean_add,mean_mul,mean_sub,mean_mul,mean_left,h₁,
    mean_add,mean_add,mean_account,mean_tilt,mean_mul,mean_add,mean_const] at he
  have ht := mul_le_mul_of_nonneg_left P.mean_delta (gap_nn hn₃)
  have hm : C - gap n ≤ P.M := by unfold gap;linarith
  have hd : 0 ≤ P.M-L+gap n := by linarith [L_lt_C]
  have hsum : 1/(n:ℝ)*(7/10*(P.D+P.Z)) ≤ 5/2*gap n*(P.D+P.Z) := by
    unfold account at he
    linarith only [he,hh,P.mean_contact hu,P.mass_gap,ht,
      mul_nonneg (sub_nonneg.mpr L_lt_C.le) P.D0,mul_nonneg hd P.D0,
      mul_nonneg hd P.Z0,mul_nonneg (gap_nn hn₃) P.D0]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn₀
  have hk : 5/2*gap n < 1/(n:ℝ)*(7/10) := by
    rw [div_mul_eq_mul_div 1 (n:ℝ),lt_div_iff₀ hn']
    linarith only [gap_budget hn]
  refine le_antisymm ?_ (add_nonneg P.D0 P.Z0)
  by_contra! hp
  exact (not_lt.mpr hsum) (by linarith only [mul_lt_mul_of_pos_right hk hp])

theorem no_gain_sharp (hc : Fintype.card ι = n) (hn : 4 ≤ n) (h : sharp n < P.M)
    (hh : sharp n * (∑ i, P.μ i*(amp (P.f i))^2) ≤
      P.mean (fun i j => bound (P.l i j) (P.f i) (P.f j))) : False := by
  have hn₀ : 0 < n := by omega
  have hn₃ : 3 ≤ n := by omega
  obtain ⟨hx,hy⟩ := P.mass_zero hu hn₀
  have hz := P.exhaust hu hc hn h.le hh
  have hs := signed_kernel hc hn₃ P.x P.b hx hy
  obtain ⟨h₂,h₃,h₄⟩ := P.b_moments
  rw [h₂,h₃,h₄,mul_pow,mul_pow,← mul_add,← normSq_eq] at hs
  change gap n*((-2)^2-2/3*(modulator^2*P.Z)) ≤ P.U at hs
  rw [show P.Z = 0 by linarith only [hz,P.Z0,P.D0],mul_zero,mul_zero,sub_zero,gap] at hs
  linarith only [h,hs,hz,P.D0,P.Z0,P.mass_gap]
end PlanarStar.Plan
