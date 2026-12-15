import SimilarityDimension.ComplexAction
import SimilarityDimension.ScalarTrace

/-! Compression to a complex subspace, linear on every operator and multiplicative on its stabilizer. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable (V : Submodule ℂ (ComplexFrame E))

def pane (X : Op E) : Module.End ℂ V :=
  V.subtype.leftInverse.comp ((extend X).comp V.subtype)

abbrev Plex (V : Submodule ℂ (ComplexFrame E)) := Fin (finrank ℂ V)

def panel : Op E →ₗ[ℝ] Matrix (Plex V) (Plex V) ℂ where
  toFun X := LinearMap.toMatrix (finBasis ℂ V) (finBasis ℂ V) (pane V X)
  map_add' X Y := by simp [pane, LinearMap.add_comp,LinearMap.comp_add]
  map_smul' r X := by
    have hh : pane V (r • X) = (r:ℂ) • pane V X := by
      unfold pane
      rw [map_smul]
      have he := Complex.coe_smul r (extend X)
      erw [←he]
      ext1 v
      simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul]
    rw [hh,map_smul]
    exact Complex.coe_smul _ (LinearMap.toMatrix _ _ (pane V X))

lemma panel_def (X : Op E) :
    panel V X = LinearMap.toMatrix (finBasis ℂ V) (finBasis ℂ V) (pane V X) := rfl

lemma pane_apply (X : Op E) (v : V) :
    pane V X v = V.subtype.leftInverse (extend X (v:ComplexFrame E)) := rfl

lemma pane_full (X : Op E) (hv : ∀ v ∈ V, extend X v ∈ V) (v : V) :
    (pane V X v : ComplexFrame E) = extend X (v:ComplexFrame E) :=
  congrArg V.subtype (LinearMap.leftInverse_apply_of_inj V.ker_subtype
    ⟨_, hv _ v.property⟩)

lemma panel_mul (X Y : Op E) (hy : ∀ v ∈ V, extend Y v ∈ V) :
    panel V (X*Y) = panel V X * panel V Y := by
  simp only [panel_def,←LinearMap.toMatrix_comp]
  congr 1
  ext1 v
  rw [LinearMap.comp_apply,pane_apply V X,pane_full V Y hy,pane_apply,map_mul]
  rfl

lemma pane_one : pane V 1 = LinearMap.id := by
  ext1 v
  rw [pane_apply,map_one]
  exact LinearMap.leftInverse_apply_of_inj V.ker_subtype v

lemma panel_one : panel V 1 = 1 := by
  rw [panel_def,pane_one,LinearMap.toMatrix_id]

lemma panel_scalar {c : ℂ} (he : ∀ v ∈ V, extend X v = c • v) :
    panel V X = c • 1 := by
  have hh : pane V X = c • (LinearMap.id : Module.End ℂ V) := by
    ext1 v
    rw [pane_apply,he _ v.property,map_smul]
    exact congrArg (c • ·) (LinearMap.leftInverse_apply_of_inj V.ker_subtype v)
  rw [panel_def,hh,map_smul,LinearMap.toMatrix_id]

@[fun_prop] lemma panel_cont : Continuous (panel V) :=
  (panel V).continuous_of_finiteDimensional

end SimilarityDimension
