import ReuleauxGaps.Hardy
import ReuleauxGaps.Near
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Passing to the corner by Fatou. -/
noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Real Filter Topology

lemma fatou_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hf : ∀ n, 0 ≤ᵐ[μ] f n)
    (hg : 0 ≤ᵐ[μ] g) (hle : ∀ n, ∫ x, f n x ∂μ ≤ 1)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ 1 := by
  have hy : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) lim
  have h : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal 1 := calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [lim] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
      lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)
    _ ≤ _ := by
      refine liminf_le_of_frequently_le ?_
      apply (Eventually.of_forall _).frequently
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hf n)]
      exact ENNReal.ofReal_le_ofReal (hle n)
  refine ⟨⟨hy,(hasFiniteIntegral_iff_ofReal hg).mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg hy]
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

def half : Set ℝ := Ioo 0 (L/2)
def area : Measure ℝ := volume.restrict half
lemma ae_half : ∀ᵐ t ∂area, t ∈ half := ae_restrict_mem measurableSet_Ioo

lemma B_nonneg (s t : ℝ) : 0 ≤ B s t := by
  unfold B K D
  positivity

lemma K_cont_zero {t : ℝ} (ht : t ∈ Ioo 0 L) :
    ContinuousAt (fun s => K s t) 0 ∧ ContinuousAt (fun s => K (L-s) t) 0 := by
  have hv := d_pos ht.1 (by linarith [ht.1,ht.2] : t ≤ 2*L)
  have h1 : D 0 t ≠ 0 := by rw [D_zero ht];exact hv.ne'
  have h2 : D (L-0) t ≠ 0 := by simp
  constructor
  · exact continuousAt_const.div (show ContinuousAt (fun s => D s t ^ 3) 0 by unfold D d;fun_prop)
      (pow_ne_zero _ h1)
  · exact continuousAt_const.div (show ContinuousAt (fun s => D (L-s) t ^ 3) 0 by unfold D d;fun_prop)
      (pow_ne_zero _ h2)

lemma B_cont_zero {t : ℝ} (ht : t ∈ half) : ContinuousAt (fun s => B s t) 0 := by
  have h1 : t ∈ Ioo 0 L := ⟨ht.1,by linarith [ht.1,ht.2]⟩
  have h2 : L-t ∈ Ioo 0 L := ⟨by linarith [h1.2],by linarith [h1.1]⟩
  obtain ⟨a,b⟩ := K_cont_zero h1
  obtain ⟨c,e⟩ := K_cont_zero h2
  exact (((a.add b).add c).add e).div_const 2

def strip : Set ℝ := Ioo 0 0.002
theorem strip_half : strip ⊆ half := by
  intro x hx
  exact ⟨hx.1,by linarith [hx.2,L_bounds.1]⟩

lemma corner_bound {f : ℝ → ℝ} (hp : ∀ x ∈ half, 0 ≤ f x)
    (hi : ∀ s ∈ strip, Integrable (fun t => B s t*f t) area)
    (he : ∀ s ∈ strip, f s + (∫ t, B s t*f t ∂area) = 1) :
    Integrable (fun t => B 0 t*f t) area ∧ (∫ t, B 0 t*f t ∂area) ≤ 1 := by
  let z := fun n : ℕ => (1 / ((n:ℝ) + 1)) * (0.001:ℝ)
  have hm (n : ℕ) : z n ∈ strip := by
    refine ⟨by dsimp [z];positivity,?_⟩
    have hn : 1/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)];simp
    change 1/((n:ℝ)+1)*0.001 < 0.002
    linarith
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa [z] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const 0.001
  have hp' (s : ℝ) : 0 ≤ᵐ[area] (fun t => B s t * f t) := by
    filter_upwards [ae_half] with t ht
    exact mul_nonneg (B_nonneg s t) (hp t ht)
  refine fatou_one (f:=fun n t => B (z n) t*f t) (fun n => hi _ (hm n))
    (fun n => hp' _) (hp' 0) (fun n => ?_) ?_
  · linarith [hp _ (strip_half (hm n)),he _ (hm n)]
  · filter_upwards [ae_half] with t ht
    exact ((B_cont_zero ht).tendsto.comp hz).mul_const (f t)
