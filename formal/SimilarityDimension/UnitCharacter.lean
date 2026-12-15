import SimilarityDimension.Panel

/-! Tangents of determinant-one stabilizers cannot act by a nonzero scalar. -/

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

def charDet (g : Spin E) := (panel V (mat g)).det

@[fun_prop] lemma charDet_cont : Continuous (charDet V) := ((panel_cont V).comp mat_cont).matrix_det

@[simp] lemma charDet_one : charDet V 1 = 1 := by
  rw [charDet,mat_one,panel_one,Matrix.det_one]

lemma charDet_mul (g u : Spin E) (hu : ∀ v ∈ V, extend (mat u) v ∈ V) :
    charDet V (g*u) = charDet V g * charDet V u := by
  rw [charDet,charDet,charDet,mat_mul,panel_mul V _ _ hu,Matrix.det_mul]

theorem Jet.traceless (h : Jet K X) [Nontrivial V] (hK : ∀ g ∈ K, charDet V g = 1)
    {c : ℂ} (he : ∀ v ∈ V, extend X v = c • v) : c = 0 := by
  obtain ⟨u,a,Z,hu,ha,hb,hd,hh⟩ := h.secants
  have hq : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hb
  letI : Nonempty (Plex V) := Fin.pos_iff_nonempty.mp (Module.finrank_pos (R:=ℂ) (M:=V))
  refine scalar_trace (fun n => panel V (Z n)) hq
    (fun n => Complex.ofReal_ne_zero.mpr (ha n).ne') (fun i j => ?_) (fun n => ?_)
  · rw [←panel_scalar V he]
    exact ((panel_cont V).matrix_elem i j).continuousAt.tendsto.comp hd
  have ht := hK _ (hu n)
  rw [charDet,hh,map_add,panel_one,map_smul] at ht
  simpa only [Complex.coe_smul] using ht

end SimilarityDimension
