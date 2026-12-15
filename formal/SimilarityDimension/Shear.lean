import SimilarityDimension.Reynolds

/-! A bounded decomposition of every unit tangent as uniformly few differences under arbitrarily small rotations. -/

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

open Submodule

theorem Heart.shear (hh : Heart H) (hc : IsClosed (H : Set (Spin E))) (hr : 0 < r) :
    ∃ (S : Set (Op E)) (_ : Fintype S) (g : S → Spin E) (C : ℝ),
      Fintype.card S ≤ finrank ℝ (Op E) ∧ 0 ≤ C ∧
      (∀ i, g i ∈ H ∧ ‖depart (g i)‖ ≤ r) ∧
      ∀ X, Jet H X → ‖X‖ ≤ 1 → ∃ Y : S → Op E, (∀ i, Jet H (Y i) ∧ ‖Y i‖ ≤ C) ∧
        ∑ i, (twirl (g i) (Y i)-Y i) = X := by
  let T := {X : Op E | ∃ (g : Spin E) (Y : Op E), g ∈ H ∧ ‖depart g‖ ≤ r ∧
    Jet H Y ∧ twirl g Y-Y=X}
  obtain ⟨S,hS,hs,hl⟩ := exists_linearIndependent ℝ T
  letI := hl.finite
  letI := Fintype.ofFinite S
  let U := Submodule.span ℝ (Set.range (Subtype.val : S → Op E))
  let B : Basis S ℝ U := Basis.span hl
  choose g Y hg hu hy hi using fun i : S => (show ∃ g : Spin E, ∃ Y : Op E,
    g ∈ H ∧ ‖depart g‖ ≤ r ∧ Jet H Y ∧ twirl g Y-Y=i.val from hS i.property)
  let P (z : S × U) := ‖B.coord z.1 z.2‖ * ‖Y z.1‖
  have ht : Continuous P :=
    continuous_prod_of_discrete_left.mpr fun i =>
      ((B.coord i).continuous_of_finiteDimensional.norm.mul (continuous_const (y:=‖Y i‖)))
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0:U) 1)).bddAbove_image
    (ht.continuousOn)
  refine ⟨S,inferInstance,g,max 0 C,hl.fintype_card_le_finrank,le_max_left _ _,
    fun i => ⟨hg i,hu i⟩,fun X hx hn => ?_⟩
  have hx' : X ∈ U := by
    rw [show U = Submodule.span ℝ T by unfold U;rw [←hs,show Set.range (Subtype.val : S → Op E) = S by ext;simp]]
    exact hh.span hc hr (fun g hg hu Y hy =>
      subset_span (show twirl g Y - Y ∈ T from ⟨g,Y,hg,hu,hy,rfl⟩)) hx
  let x : U := ⟨X,hx'⟩
  let c (i : S) := B.repr x i
  refine ⟨fun i => c i • Y i,fun i => ⟨(tangent H hc).smul_mem _ (hy i),?_⟩,?_⟩
  · rw [norm_smul]
    exact (show P (i,x) ≤ C from hC ⟨(i,x),⟨Set.mem_univ _,
      by change dist X (0:Op E) ≤ 1;rw [dist_zero_right];exact hn⟩,rfl⟩).trans (le_max_right _ _)
  simp only [map_smul,←smul_sub,hi]
  have he := congrArg U.subtype (B.sum_repr x)
  rw [map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [map_smul]
  exact congrArg (c i • ·) (congrArg U.subtype (Basis.span_apply hl i)).symm

end SimilarityDimension
