import PlaneDiameter.Active

/-! The contact disk enclosure is contained in the convex hull of the labelled trace. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma enclosed {k : Param} {θ : ℝ} (hb : phase (beta θ)) (hp : 0 < beta θ) :
    body k θ ⊆ convexHull ℝ (trace k θ) := by
  intro z hz
  have hn := barrier_nonpos.mpr hz
  rcases eq_or_lt_of_le hn with h|h
  · exact subset_convexHull ℝ _ (on_boundary hb hp h)
  let f (t : ℝ) := barrier k θ (z + t • (1:ℂ))
  have hc : Continuous f := by
    unfold f barrier
    simp only [Complex.real_smul,mul_one]
    fun_prop
  have he (s : ℝ) (hs : |s| = 2) : 0 ≤ f s := by
    have hz' : ‖z‖ ≤ radius (beta θ) := hz.1
    have h1 : ‖s • (1:ℂ)‖ = 2 := by rw [smul_norm,Real.norm_eq_abs,norm_one,mul_one,hs]
    have h2 := norm_sub_le (z + s • (1:ℂ)) z
    rw [add_sub_cancel_left,h1] at h2
    refine le_trans ?_ (le_max_left (‖z+s • (1:ℂ)‖-radius (beta θ)) _)
    linarith [(radius_range hb).2]
  have h0 : f 0 < 0 := by simpa [f] using h
  obtain ⟨a,ha,hf⟩ := intermediate_value_Icc' (show (-2:ℝ) ≤ 0 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f (-2)) from ⟨h0.le,he _ (by norm_num)⟩)
  obtain ⟨b,hd,hg⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f 2) from ⟨h0.le,he _ (by norm_num)⟩)
  have hl : a<0 := ha.2.lt_of_ne (by intro e; rw [e] at hf; exact h0.ne hf)
  have hu : 0<b := hd.1.lt_of_ne (by intro e; rw [← e] at hg; exact h0.ne hg)
  have hg' := sub_pos.mpr (hl.trans hu)
  have hz1 : z+a • (1:ℂ) ∈ trace k θ := on_boundary hb hp hf
  have hz2 : z+b • (1:ℂ) ∈ trace k θ := on_boundary hb hp hg
  have hm := convex_convexHull ℝ (trace k θ) (subset_convexHull ℝ _ hz1)
    (subset_convexHull ℝ _ hz2) (div_nonneg hu.le hg'.le)
    (div_nonneg (neg_nonneg.mpr hl.le) hg'.le)
    (show b/(b-a) + -a/(b-a) = 1 by field_simp; ring)
  have hi : (b/(b-a)) • (z+a • (1:ℂ)) + (-a/(b-a)) • (z+b • (1:ℂ))=z := by
    simp only [Complex.real_smul]
    have hne : (b:ℂ)-a ≠ 0 := by exact_mod_cast hg'.ne'
    push_cast
    field_simp
    ring
  erw [hi] at hm
  exact hm
