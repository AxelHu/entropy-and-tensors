import ReuleauxGaps.Schur

/-! Energy obstruction for an integrable signed eigenfunction. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter

def term (A : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ × ℝ) := u z.1 * (A z.1 z.2 * u z.2)

theorem energy {u : ℝ → ℝ} {A : ℝ → ℝ → ℝ}
    (hm : Measurable u) (hu : Integrable u area)
    (hA : Measurable (Function.uncurry A))
    (hb : ∀ s ∈ half, ∀ t ∈ half, |A s t| ≤ 3)
    (hs : ∀ s ∈ half, ∀ t ∈ half, |A s t + A t s - 1| ≤ 3/2 * (s*t)/(max s t)^2)
    (hz : (∫ s, u s ∂area) = 0)
    (hd : ∀ s ∈ half, cost u s ≤ 3/5 * (u s * ∫ t, A s t * u t ∂area)) :
    u =ᵐ[area] 0 := by
  let K := term A u
  let T := fun z : ℝ × ℝ => u z.1 * u z.2
  have kt : Integrable T (area.prod area) := hu.mul_prod hu
  have hk : Integrable K (area.prod area) := by
    have h' : ∀ᵐ z ∂area.prod area, ‖Function.uncurry A z‖ ≤ 3 := by
      filter_upwards [ae_pair] with z h
      exact hb z.1 h.1 z.2 h.2
    convert kt.mul_bdd hA.aestronglyMeasurable h' using 1
    funext z
    dsimp [K,T,term,Function.uncurry]
    ring
  have kl : Integrable (fun s => ∫ t, K (s,t) ∂area) area := hk.integral_prod_left
  have cp : 0 ≤ᵐ[area] cost u := by
    filter_upwards [ae_half] with x hx
    exact mul_nonneg hx.1.le (sq_nonneg _)
  have hmj : cost u ≤ᵐ[area] fun s => 3/5 * ∫ t, K (s,t) ∂area := by
    filter_upwards [ae_half] with x hx
    simpa only [K,term,integral_const_mul] using hd x hx
  have cm : Measurable (cost u) := measurable_id.mul (hm.pow_const 2)
  have ci : Integrable (cost u) area := by
    apply (kl.const_mul (3/5)).mono' cm.aestronglyMeasurable
    filter_upwards [cp,hmj] with s h1 h2
    rw [Real.norm_of_nonneg h1]
    exact h2
  have low := integral_mono_ae ci (kl.const_mul (3/5)) hmj
  rw [integral_const_mul, ← integral_prod _ hk] at low
  have zero : (∫ z, T z ∂area.prod area) = 0 := by
    rw [integral_prod _ kt]
    simp [T,integral_const_mul,hz]
  obtain ⟨hi,he⟩ := charge_bound hm ci
  have upper := integral_mono_ae ((hk.add hk.swap).sub kt)
    ((hi.add hi.swap).const_mul (3/4)) (by
      filter_upwards [ae_pair] with z h
      have ha := absorb (x:=u z.1) (y:=u z.2) h.1.1 (hs z.1 h.1 z.2 h.2)
      simp only [K,T,term,charge,cost,Pi.add_apply,Pi.sub_apply,Function.comp_apply,Prod.fst_swap,
        Prod.snd_swap]
      linarith only [ha])
  rw [integral_sub' (hk.add hk.swap) kt, integral_add' hk hk.swap,integral_const_mul,
      integral_add' hi hi.swap] at upper
  simp only [Function.comp_def,integral_prod_swap,zero] at upper
  have zeroC : (∫ s, cost u s ∂area) = 0 := by
    linarith [integral_nonneg_of_ae cp]
  have hc := (integral_eq_zero_iff_of_nonneg_ae cp ci).mp zeroC
  filter_upwards [hc,ae_half] with s h hx
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hx.1.ne')
