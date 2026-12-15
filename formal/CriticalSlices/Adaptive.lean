import CriticalSlices.Forest

/-! All noncritical lines admit a tree with the same positive exponent saving. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {A B : Type u} [Fintype A] [Fintype B] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {D : SIFS A E} {V S : Submodule ℝ E} {d δ η t R C : ℝ}

variable {X : Set E}

theorem Gap.rotate (hg : Gap D d V) (hk : IsCompact X) (hx : X.Nonempty)
    (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∉ V, ‖z‖ = 1 → Nonempty (Forest D (ℝ ∙ z) d (1-η)) := by
  obtain ⟨δ,hδ,hH⟩ := hg
  let q := 2*(finrank ℝ E:ℝ)+1
  let η := min 1 (δ/4/q)
  have hq : 0 < q := by unfold q;positivity
  have hη : 0 < η := by unfold η;positivity
  refine ⟨η,hη,?_⟩
  intro z hz hn
  let S := sweep D z
  have hs : D.Stable S := sweep_stable D z
  have hS : ¬ S ≤ V := fun h => hz (h (sweep_mem D z))
  obtain ⟨l⟩ := menu_for D hn
  have ht (t) (ht : 0 < t) : ∃ i : Plan D d, d-t < i.sys.dim ∧
      d + δ < i.sys.costV S := by
    obtain ⟨i,hi,h⟩ := hH t ht
    exact ⟨i,hi,h S hs hS⟩
  have h₁ : η*(2*finrank ℝ S+1) < δ/2 := by
    have hm : η*q ≤ δ/4 := (le_div_iff₀ hq).mp (min_le_right _ _)
    apply lt_of_le_of_lt _ (hm.trans_lt (by linarith))
    unfold q
    gcongr
    exact Submodule.finrank_le _
  choose I ft T H using fun i : ℕ => l.stage hδ hη (min_le_left _ _) h₁ hs ht hk hx ha hd he
    (t:=1/((i:ℝ)+1)) (by positivity)
  obtain ⟨m,hm,h⟩ := repeat_slow T
  let time : Pace := ⟨fun i => T (m i),fun i => 1/((m i:ℝ)+1),
    fun i => (H (m i)).1,tendsto_one_div_add_atTop_nhds_zero_nat.comp hm,h⟩
  exact ⟨⟨time,fun i => I (m i),fun i => (H (m i)).2.1,
    fun i g hh => Classical.choice ((H (m i)).2.2 g hh)⟩⟩

end FixedSlices
