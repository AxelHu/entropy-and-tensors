import ExtremeBalls.Cover
import ExtremeBalls.Directions

/-! Each single removal strictly improves the k-optimized smallest enclosing radius. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {V : Type} [DecidableEq V] [Fintype V] {A : Finset V} {n k : ℕ}
namespace Scale
variable (s : Scale n)

lemma repair (ha : #A=n+k) (hs : n < Fintype.card V) (I : Panel A n)
    (z : Label A n) (u : Space V)
    (hj : ∀ i : ↥A, i.val ∈ I.val → Sum.inl i ≠ z → Ready (s.centre I.val) u s.rho (axis i.val))
    (hk : ∀ j : Fan I.val, Sum.inr ⟨I,j⟩ ≠ z → Ready (s.centre I.val) u s.rho (s.point I.val j)) :
    Fits (s.loc A) s.rho k (· ≠ z) := by
  let D := omitSet A n I.val
  refine ⟨D,by unfold D; rw [omit_count (panel_sub I),panel_size]; omega,?_⟩
  have hr : ∀ w, (w ≠ z ∧ w ∉ D) → Ready (s.centre I.val) u s.rho (s.loc A w) := by
    rintro (i|⟨J,j⟩) ⟨h,h'⟩
    · exact hj i (by simpa [D] using h') h
    by_cases hJ : I=J
    · subst J
      exact hk j h
    exact .inl (s.other_cloud (panel_size J) (outside hs J) (panel_size I)
      (fun e => hJ (Subtype.ext e)) j)
  obtain ⟨x,hx⟩ := walk _ _ hr
  exact ⟨x,fun w hw h => hx _ ⟨hw,h⟩⟩

theorem extreme (hn : 0 < n) (ha : #A=n+k) (hs : n < Fintype.card V) :
    Exact (s.loc A) s.rho k := by
  refine ⟨s.cannot hn ha hs,?_⟩
  rintro (i|⟨I,j⟩)
  · obtain ⟨J,hj,hj',he⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr i.property)
      (by simpa using hn : #({i.val} : Finset V) ≤ n) (by omega)
    let P : Panel A n := ⟨J,mem_powersetCard.mpr ⟨hj',he⟩⟩
    obtain ⟨h1,h2⟩ := s.free_anchor (panel_size P) (outside hs P) (singleton_subset_iff.mp hj)
    exact s.repair ha hs P _ _ (fun v hv hh =>
      h1 _ hv (fun e => hh (congrArg Sum.inl (Subtype.ext e)))) (fun j _ => h2 j)
  obtain ⟨u,h1,h2⟩ := s.free_cloud (panel_size I) (outside hs I) j
  exact s.repair ha hs I _ u (fun v hv _ => h1 _ hv)
    (fun l he => h2 l (fun e => he (e ▸ rfl)))

end Scale

#print axioms Scale.extreme

end ExtremeBalls
