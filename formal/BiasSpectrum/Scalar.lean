import BiasSpectrum.Projection
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.WellFoundedSet

/-! Scalar consequences of local compact models. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

variable {C : Set ℝ}

lemma largest_element (hC : BddAbove C) (hc : IsClosed C)
    (h : ∀ x ∈ C, MinimumAt (· ≤ ·) C x) {D : Set ℝ} (hd : D ⊆ C) (hne : D.Nonempty) :
    ∃ x ∈ D, ∀ y ∈ D, y ≤ x := by
  have h₀ := hC.mono hd
  have hs := csSup_mem_closure hne h₀
  obtain ⟨x,hx,hxd⟩ := mem_closure_iff_nhds.mp hs _ (h _ (closure_minimal hd hc hs))
  exact ⟨x,hxd,fun y hy => (le_csSup h₀ hy).trans (hx (hd hxd))⟩

lemma no_increasing_chain (hC : BddAbove C) (hc : IsClosed C)
    (h : ∀ x ∈ C, MinimumAt (· ≤ ·) C x) : C.WellFoundedOn (· > ·) := by
  unfold Set.WellFoundedOn
  rw [WellFounded.wellFounded_iff_has_min]
  intro s hs
  obtain ⟨x,⟨a,ha,rfl⟩,hm⟩ := largest_element hC hc h
    (D:=Subtype.val '' s) (by rintro _ ⟨b,_,rfl⟩; exact b.property) (hs.image Subtype.val)
  exact ⟨a,ha,fun b hb => not_lt_of_ge (hm b (mem_image_of_mem _ hb))⟩

/-- A single bounded conductor controls a whole neighborhood. -/
structure Window (x : ℝ) (C : Set ℝ) (a : Rank) where
  X : Type
  topology : TopologicalSpace X
  t2 : @T2Space X topology
  L : Set X
  coeff : X → ℝ
  O : Set ℝ
  compact : @IsCompact X topology L
  continuous : @Continuous X ℝ topology _ coeff
  open_O : IsOpen O
  mem_O : x ∈ O
  local_cover : O ∩ C ⊆ coeff '' L
  rational : ∀ y ∈ L, ∃ r : ℚ, (r:ℝ) = coeff y
  minimum : ∀ y ∈ L, @MinimumAt X topology (fun u v => coeff u ≤ coeff v) L y
  terminal : ∀ y ∈ @stage X topology L a, coeff y = 0

theorem scalar_result {a : Rank} (hC : C ⊆ Icc 0 1) (hc : IsClosed C)
    (models : ∀ x ∈ C, 0 < x → Nonempty (Window x C a)) (h₀ : 0 ∈ stage C a) :
    (∀ x ∈ C, ∃ r : ℚ, (r:ℝ) = x) ∧ stage C a = {0} ∧ C.WellFoundedOn (· > ·) := by
  have hu : ∀ x ∈ C, (∃ r : ℚ, (r:ℝ) = x) ∧ (x ∈ stage C a → x = 0) ∧
      MinimumAt (· ≤ ·) C x := by
    intro x hx
    rcases (hC hx).1.eq_or_lt with h|h
    · subst x
      exact ⟨⟨0,by simp⟩,fun _ => rfl,Eventually.of_forall fun _ hy => (hC hy).1⟩
    obtain ⟨F⟩ := models x hx h
    letI := F.topology
    letI := F.t2
    obtain ⟨y,hy,e⟩ := F.local_cover ⟨F.mem_O,hx⟩
    refine ⟨e ▸ F.rational _ hy,?_,?_⟩
    · intro hs
      have h' := stage_neighborhood F.open_O F.local_cover a ⟨F.mem_O,hs⟩
      obtain ⟨z,hz,ez⟩ := compact_stage_image F.compact F.continuous a h'
      exact ez.symm.trans (F.terminal _ hz)
    · have h' := minimum_image (S:=(· ≤ ·)) F.compact F.continuous F.minimum
        (fun _ _ h₁ => h₁) x
      filter_upwards [F.open_O.mem_nhds F.mem_O,h'] with z hz hz'
      exact fun h₁ => hz' (F.local_cover ⟨hz,h₁⟩)
  exact ⟨fun x hx => (hu _ hx).1, Subset.antisymm
    (fun x hx => (hu _ (stage_subset _ _ hx)).2.1 hx) (singleton_subset_iff.mpr h₀),
    no_increasing_chain ⟨1,fun _ hx => (hC hx).2⟩ hc (fun x hx => (hu _ hx).2.2)⟩

#print axioms scalar_result

end
end BiasSpectrum
