import PlaneDiameter.Shape
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Support

/-! Attainment of the actual Borel-law supremum on compact sets,
and its relation to measure support. -/
noncomputable section
namespace PlaneDiameter.CompactLaw
open Set MeasureTheory

/-- Every compactly supported trial probability is the pushforward of
an actual probability on the compact subtype. -/
theorem exists_subtype_law {X : Set ℂ} (hX : MeasurableSet X) {μ : Measure ℂ}
    (hμ : IsProbabilityMeasure μ) (hs : ∀ᵐ z ∂μ, z∈X) :
    ∃ ν : ProbabilityMeasure X, ν.toMeasure.map ((↑) : X → ℂ) = μ := by
  let ν : Measure X := μ.comap ((↑) : X → ℂ)
  have h : ν.map ((↑) : X → ℂ) = μ := by
    rw [show ν = μ.comap ((↑) : X → ℂ) from rfl,map_comap_subtype_coe hX]
    exact Measure.restrict_eq_self_of_ae_mem hs
  letI : IsProbabilityMeasure ν := by
    constructor
    have e := congrArg (fun γ : Measure ℂ => γ univ) h
    change (ν.map ((↑) : X → ℂ)) univ = μ univ at e
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at e
    exact e.trans hμ.measure_univ
  exact ⟨⟨ν,inferInstance⟩,h⟩

/-- Energy after subtype inclusion is the integral of the distance
function against the genuine product probability of the compact law. -/
theorem energy_subtype_law {X : Set ℂ} (hc : IsCompact X)
    (ν : ProbabilityMeasure X) :
    energy (ν.toMeasure.map ((↑) : X → ℂ)) =
      ∫ z : X × X, dist (z.1 : ℂ) (z.2 : ℂ) ∂ν.prod ν := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hc
  have hm : MeasurableEmbedding ((↑) : X → ℂ) := MeasurableEmbedding.subtype_coe hc.measurableSet
  rw [energy,hm.integral_map]
  simp_rw [hm.integral_map]
  rw [ProbabilityMeasure.toMeasure_prod,integral_prod]
  exact Continuous.integrable_of_hasCompactSupport
    ((continuous_subtype_val.comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd))
    (HasCompactSupport.of_compactSpace _)

/-- Compactness of probability measures in the weak topology and
continuity of the pair-distance integral yield a maximizing law. -/
theorem price_attained {X : Set ℂ} (hc : IsCompact X) (hn : X.Nonempty) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x∈X) ∧ energy μ = price X := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hc
  let f : C(X×X,ℝ) :=
    ⟨fun z => dist (z.1:ℂ) (z.2:ℂ),
      (continuous_subtype_val.comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd)⟩
  let F (ν : ProbabilityMeasure X) : ℝ := ∫ z, f z ∂ν.prod ν
  have hF : Continuous F :=
    (ProbabilityMeasure.continuous_integral_continuousMap f).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  obtain ⟨x,hx⟩ := hn
  let ν₀ : ProbabilityMeasure X := ⟨Measure.dirac (⟨x,hx⟩:X),inferInstance⟩
  obtain ⟨ν,_,hmax⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (ProbabilityMeasure X)).Nonempty from ⟨ν₀,mem_univ _⟩) hF.continuousOn
  let μ := ν.toMeasure.map ((↑) : X → ℂ)
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  have hs : ∀ᵐ z ∂μ, z∈X :=
    (ae_map_iff measurable_subtype_coe.aemeasurable hc.measurableSet).mpr
      (Filter.Eventually.of_forall fun x : X => x.property)
  have hbound : ∀ t ∈ values X, t ≤ energy μ := by
    rintro _ ⟨γ,hγ,hγX,rfl⟩
    obtain ⟨η, rfl⟩ := exists_subtype_law hc.measurableSet hγ hγX
    rw [show energy μ = F ν from energy_subtype_law hc ν,
      show energy (η.toMeasure.map ((↑) : X → ℂ)) = F η from energy_subtype_law hc η]
    exact hmax (mem_univ η)
  have he : energy μ ∈ values X := ⟨μ,hμ,hs,rfl⟩
  refine ⟨μ,hμ,hs,le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨energy μ,hbound⟩ he
  · exact csSup_le ⟨energy μ,he⟩ hbound


theorem energy_map_isometry (g : ℂ → ℂ) (hg : Isometry g) (μ : Measure ℂ) :
    energy (μ.map g) = energy μ := by
  have hm := hg.isClosedEmbedding.measurableEmbedding
  rw [energy,hm.integral_map]
  simp_rw [hm.integral_map,hg.dist_eq]
  rfl

/-- Equality for general nonempty compact diameter-at-most-one sets
is equivalent to an aligned inclusion and containment of the support
of a maximizing probability of the Reuleaux triangle. -/
theorem equal_price_iff_support {X : Set ℂ} (ht : Tests) (hc : IsCompact X) (hn : X.Nonempty)
    (hd : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) :
    price X = price reuleaux ↔ ∃ c d, aligned c d '' X ⊆ reuleaux ∧
      ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
        energy μ = price reuleaux ∧ μ.support ⊆ aligned c d '' X := by
  constructor
  · intro he
    obtain ⟨c,d,h⟩ := equality ht hn hd he
    let g := aligned c d
    have hg : Isometry g := Isometry.of_dist_eq (aligned_isom c d)
    have hsubset : g '' X ⊆ reuleaux := image_subset_iff.mpr h
    obtain ⟨μ,hμ,hμX,hE⟩ := price_attained hc hn
    have hp : ∀ᵐ z ∂μ.map g, z∈g '' X :=
      (ae_map_iff hg.continuous.measurable.aemeasurable (hc.image hg.continuous).measurableSet).mpr
        (hμX.mono fun x hx => mem_image_of_mem g hx)
    exact ⟨c,d,hsubset,μ.map g,Measure.isProbabilityMeasure_map hg.continuous.measurable.aemeasurable,
      (energy_map_isometry g hg μ).trans (hE.trans he),
      Measure.support_subset_of_isClosed (hc.image hg.continuous).isClosed hp⟩
  · rintro ⟨c,d,_,μ,hμ,hE,hS⟩
    let g := aligned c d
    let q : ℂ → ℂ := fun z => turn (-d)*z+c
    have hg : Isometry g := Isometry.of_dist_eq (aligned_isom c d)
    have hqg (x : ℂ) : q (g x) = x := by
      have hInv : turn (-d)*turn d = 1 := by rw [mul_comm]; exact unrotate d
      simp only [q,g,aligned,←mul_assoc,hInv,one_mul,sub_add_cancel]
    have hgq (x : ℂ) : g (q x) = x := by
      simp only [q,g,aligned,add_sub_cancel_right,←mul_assoc,unrotate,one_mul]
    have hq : Isometry q := Isometry.of_dist_eq fun x y => by
      rw [← hg.dist_eq (q x) (q y),hgq,hgq]
    have hp : ∀ᵐ z ∂μ.map q, z∈X := by
      apply (ae_map_iff hq.continuous.measurable.aemeasurable
        (p := fun z => z ∈ X) hc.measurableSet).mpr
      filter_upwards [μ.support_mem_ae] with z hz
      obtain ⟨x,hx,rfl⟩ := hS hz
      rwa [hqg]
    have hb : BddAbove (values X) := by
      refine ⟨price reuleaux,?_⟩
      rintro _ ⟨γ,hγ,hs,rfl⟩
      exact global_diameter ht reference hd γ hγ hs
    refine le_antisymm (maximum ht hn hd) ?_
    rw [← hE,← energy_map_isometry q hq μ]
    exact le_csSup hb ⟨μ.map q,Measure.isProbabilityMeasure_map hq.continuous.measurable.aemeasurable,hp,rfl⟩

end PlaneDiameter.CompactLaw
