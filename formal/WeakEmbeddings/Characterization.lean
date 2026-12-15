import WeakEmbeddings.Embedding
import WeakEmbeddings.Converse

/-! For targets with bounded clustering, testing only two maps on the real line characterizes the segment obstruction. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ψ : A → Sim F} {Y : Set F}

/-- No ambient or source dimension condition is necessary beyond finite dimensionality.
In the converse it suffices to test affine images of binary attractors in the line. -/
theorem noSegment_iff_binary [FiniteDimensional ℝ F] [Fintype A]
    (hY : Attr ψ Y) (hc : Clusters ψ Y) :
    NoSegment Y ↔
      ∀ (φ : Bool → Sim ℝ) (X : Set ℝ) (f : Emb ℝ F),
        Attr φ X → Set.MapsTo (ev f) X Y →
        (∃ x ∈ X, ∃ y ∈ X, ev f x ≠ ev f y) →
        ∀ i : Bool, ∃ n : ℕ, 0 < n ∧ ∃ v : List A, v ≠ [] ∧ (φ i).r^n = (word ψ v).r := by
  constructor
  · rintro hs _ _ _ hX hf ⟨x,hx,y,hy,hxy⟩ i
    exact affine_image hX hY hc hs hf hx hy hxy i
  intro h
  by_contra hs
  obtain ⟨φ,X,f,hX,hf,he,hu⟩ := segment_obstruction hs ψ
  obtain ⟨n,hn,v,_,h⟩ := h φ X f hX hf he false
  exact hu n hn v h

end WeakEmbeddings
