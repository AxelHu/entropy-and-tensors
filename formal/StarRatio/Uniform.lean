import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The normalized invariant measure on the unit sphere. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000
open scoped Pointwise

abbrev Shell (E : Type*) [NormedAddCommGroup E] := ↥(sphere (0:E) 1)

variable (E) in
def uniform : Measure (Shell E) :=
  let σ := (volume : Measure E).toSphere
  (σ Set.univ)⁻¹ • σ

instance : IsProbabilityMeasure (uniform E) := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero (volume : Measure E))).ne'
    (measure_ne_top _ _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [InnerProductSpace ℝ E] in
lemma norm_shell (u : Shell E) : ‖(u:E)‖ = 1 := norm_eq_of_mem_sphere u

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma inner_shell (u v : Shell E) : |⟪(u:E),(v:E)⟫| ≤ 1 := by
  simpa only [norm_shell,one_mul] using abs_real_inner_le_norm (u:E) (v:E)

def turn (e : E ≃ₗᵢ[ℝ] E) : Shell E ≃ₜ Shell E :=
  e.toHomeomorph.subtype (fun x => by
    change x ∈ sphere (0:E) 1 ↔ e x ∈ sphere (0:E) 1
    rw [mem_sphere,mem_sphere,dist_zero_right,dist_zero_right,e.norm_map])

omit [Nontrivial E] in
lemma turn_preserve (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (turn e) (uniform E) (uniform E) := by
  unfold uniform
  apply MeasurePreserving.smul_measure
  have hm := (turn e).continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs]
  congr 1
  rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding
    (Set.Ioo (0:ℝ) 1 • Subtype.val '' s)]
  congr 1
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨r,hr,_,⟨turn e u,hu,rfl⟩,(e.map_smul r u).symm⟩
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,he⟩
    refine ⟨r,hr,_,⟨(turn e).symm u,?_,rfl⟩,?_⟩
    · simpa only [Set.mem_preimage,Homeomorph.apply_symm_apply] using hu
    · apply e.injective
      change e (r • e.symm u) = _
      rwa [e.map_smul,e.apply_symm_apply]

omit [Nontrivial E] in
lemma zonal (x y : Shell E) (f : ℝ → ℝ) :
    (∫ u, f ⟪(x:E),(u:E)⟫ ∂uniform E) = ∫ u, f ⟪(y:E),(u:E)⟫ ∂uniform E := by
  let e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((x:E)-(y:E)))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub ((norm_shell x).trans (norm_shell y).symm)
  rw [← (turn_preserve e).integral_comp (turn e).measurableEmbedding (fun u => f ⟪(y:E),(u:E)⟫)]
  exact integral_congr_ae (Eventually.of_forall fun u =>
    congrArg f ((e.inner_map_map x u).symm.trans (by rw [he];rfl)))

lemma avg_int {f : Shell E → ℝ} (hf : Continuous f) :
    Integrable f (uniform E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end StarRatio
