import BiasSpectrum.Descent
import Mathlib.Topology.Separation.Hausdorff

/-! Projection from a compact family of laws to a single Fourier
coefficient preserves the local order and cannot raise the rank. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  {C D : Set X} {f : X → Y} {y : Y}

lemma lift_closure (hc : IsCompact C) (hf : Continuous f) (h : D ⊆ C)
    (hy : y ∈ closure (f '' D)) : ∃ x ∈ C, f x = y ∧ x ∈ closure D := by
  have h₁ : closure D ⊆ C := closure_minimal h hc.isClosed
  have h₂ : IsCompact (closure D) := hc.of_isClosed_subset isClosed_closure h₁
  obtain ⟨x,hx,he⟩ := closure_minimal (image_mono subset_closure) (h₂.image hf).isClosed hy
  exact ⟨x,h₁ hx,he,hx⟩

lemma lift_derived (hc : IsCompact C) (hf : Continuous f) (h : D ⊆ C)
    (hy : y ∈ derivedSet (f '' D)) : ∃ x ∈ C, f x = y ∧ x ∈ derivedSet D := by
  let S := D ∩ {x | f x ≠ y}
  have hm : y ∈ closure (f '' S) := by
    apply mem_closure_iff_nhds.mpr
    intro V hv
    obtain ⟨z,⟨hz,⟨x,hx,rfl⟩⟩,hne⟩ := accPt_iff_nhds.mp hy V hv
    exact ⟨f x,hz,⟨x,⟨hx,hne⟩,rfl⟩⟩
  obtain ⟨x,hx,hxy,hs⟩ := lift_closure hc hf (inter_subset_left.trans h) hm
  refine ⟨x,hx,hxy,accPt_iff_nhds.mpr ?_⟩
  intro V hv
  obtain ⟨z,hz,hzD,hz'⟩ := mem_closure_iff_nhds.mp hs V hv
  exact ⟨z,⟨hz,hzD⟩,fun he => hz' ((congrArg f he).trans hxy)⟩

lemma compact_stage_image (hc : IsCompact C) (hf : Continuous f) (a : Rank) :
    stage (f '' C) a ⊆ f '' stage C a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    by_cases h₀ : a = 0
    · simp [h₀]
    intro y hy
    have ha : 0 < a := bot_lt_iff_ne_bot.mpr h₀
    letI : Nonempty (Set.Iio a) := ⟨⟨0,ha⟩⟩
    let T := fun b : Set.Iio a => C ∩ (f ⁻¹' {y} ∩ derivedSet (stage C b.1))
    have ht : ∀ b, IsCompact (T b) := fun _ => hc.inter_right
      ((isClosed_singleton.preimage hf).inter (isClosed_derivedSet _))
    have hdir : Directed (· ⊇ ·) T := by
      intro i j
      refine ⟨⟨max i.1 j.1,max_lt (show i.1 < a from i.2) (show j.1 < a from j.2)⟩,?_,?_⟩
      · exact fun x hx => ⟨hx.1,hx.2.1,
          derivedSet_mono _ _ (stage_anti (le_max_left _ _)) hx.2.2⟩
      · exact fun x hx => ⟨hx.1,hx.2.1,
          derivedSet_mono _ _ (stage_anti (le_max_right _ _)) hx.2.2⟩
    have hn : ∀ i, (T i).Nonempty := by
      intro i
      obtain ⟨x,hx,he,hx'⟩ := lift_derived hc hf (stage_subset C i.1)
        (derivedSet_mono _ _ (ih i.1 i.2) ((mem_stage.mp hy).2 _ i.2))
      exact ⟨x,hx,he,hx'⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      T hdir hn ht (fun i => (ht i).isClosed)
    have e : ∀ i, x ∈ T i := mem_iInter.mp hx
    exact ⟨x,mem_stage.mpr ⟨(e ⟨0,ha⟩).1, fun b hb => (e ⟨b,hb⟩).2.2⟩,
      (e ⟨0,ha⟩).2.1⟩

lemma minimum_image {R : X → X → Prop} {S : Y → Y → Prop}
    (hc : IsCompact C) (hf : Continuous f) (h : ∀ x ∈ C, MinimumAt R C x)
    (hs : ∀ x z, R x z → S (f x) (f z)) (y : Y) : MinimumAt S (f '' C) y := by
  let D := C ∩ {x | ¬ S y (f x)}
  have hn : y ∉ closure (f '' D) := by
    intro hy
    obtain ⟨x,hx,e,hd⟩ := lift_closure hc hf inter_subset_left hy
    obtain ⟨z,hz,hzC,hz'⟩ := mem_closure_iff_nhds.mp hd _ (h _ hx)
    exact hz' (e ▸ hs x z (hz hzC))
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with z hz
  rintro ⟨x,hx,rfl⟩
  by_contra he
  exact hz (subset_closure (mem_image_of_mem f (show x ∈ D from ⟨hx,he⟩)))

#print axioms compact_stage_image

end
end BiasSpectrum
