import SimilarityDimension.Heart
import SimilarityDimension.NormalizedHaar

/-! Averaging tangents over a compact patch. In a heart the average is zero, so arbitrarily small conjugacy differences span. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open MeasureTheory Submodule

omit [FiniteDimensional ℝ E] in
lemma patch_move {V : Submodule ℝ (Op E)}
    (hu : ∀ g ∈ H, ‖depart g‖ ≤ r → ∀ X, Jet H X → twirl g X-X ∈ V) :
    ∀ g ∈ patch H r, ∀ X, Jet H X → twirl g X-X ∈ V := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hu g hg.1 hg.2
  | one => simp
  | mul a b _ hb ia ib =>
    intro X hx
    rw [twirl_mul]
    simpa only [sub_add_sub_cancel] using V.add_mem
      (ia _ (hx.twirl (patch_le _ _ hb))) (ib _ hx)
  | inv a ha ih =>
    intro X hx
    have ht := V.neg_mem (ih _ (hx.twirl (H.inv_mem (patch_le _ _ ha))))
    simpa only [←twirl_mul,mul_inv_cancel,twirl_one,neg_sub] using ht

lemma Heart.span (hh : Heart H) (hc : IsClosed (H : Set (Spin E))) (hr : 0 < r)
    {V : Submodule ℝ (Op E)}
    (hu : ∀ g ∈ H, ‖depart g‖ ≤ r → ∀ X, Jet H X → twirl g X-X ∈ V)
    (hx : Jet H X) : X ∈ V := by
  let G := patch H r
  letI : CompactSpace G := isCompact_iff_compactSpace.mp (patch_closed hc hr).isCompact
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ := uniformHaar G
  let F (g : G) := twirl (g:Spin E) X
  have hi : Integrable F μ := haar_integrable ((twirl_cont X).comp continuous_subtype_val)
  let Y := ∫ g, F g ∂μ
  have hj : Jet H Y := by
    change Y ∈ tangent H hc
    exact (tangent H hc).convex.integral_mem (tangent H hc).closed_of_finiteDimensional
      (Eventually.of_forall (fun g : G => hx.twirl (patch_le _ _ g.property))) hi
  have ht : Central H Y := by
    apply central_of_small hr
    intro g hg he
    unfold Y
    rw [←LinearIsometry.integral_comp_comm]
    have hf : (fun u => twirl g (F u)) = fun u => F (⟨g,patch_in hg he⟩ * u) := by
      funext u
      exact (twirl_mul _ _ _).symm
    rw [hf,integral_mul_left_eq_self]
  have hV : (∫ g, F g-X ∂μ) ∈ V :=
    V.convex.integral_mem V.closed_of_finiteDimensional
      (Eventually.of_forall fun g : G => patch_move hu _ g.property X hx)
      (hi.sub (integrable_const X))
  rw [integral_sub hi (integrable_const _),integral_const,
    probReal_univ,one_smul,show (∫ g, F g ∂μ) = 0 from hh _ hj ht,zero_sub] at hV
  exact V.neg_mem_iff.mp hV

end SimilarityDimension
