import PrimitiveInverse.Low

/-! A basis of new coordinates on each support, relative to products
of the smaller supports. The family need not be countable. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ} [Fact p.Prime]
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

structure Frame (u : Ultrafilter ℕ) (p : ℕ) (n : ℕ → κ → ℕ) (t : Finset κ) where
  J : Slot κ → Type
  b : ∀ s, J s → Word p n
  sub : ∀ s, J s → s.val ⊆ t
  mem : ∀ s j, b s j ∈ forms p n s.val
  total : ∀ s : Slot κ, s.val ⊆ t → forms p n s.val ≤
    low u p n s.val ⊔ Submodule.span (ZMod p) (range (b s))
  free : ∀ (s : Slot κ) {I : Type} [Fintype I] (i : I → J s), Function.Injective i →
    ∀ a : I → ZMod p, (∑ j, a j • b s (i j)) ∈ low u p n s.val → ∀ j, a j = 0

theorem frame_exists (u : Ultrafilter ℕ) (p : ℕ) [Fact p.Prime]
    (n : ℕ → κ → ℕ) (t : Finset κ) : Nonempty (Frame u p n t) := by
  choose K hK using fun s : Slot κ => (low u p n s.val).exists_isCompl
  let C := fun s : Slot κ => if s.val ⊆ t then forms p n s.val ⊓ K s else ⊥
  let B := fun s => Module.Basis.ofVectorSpace (ZMod p) (C s)
  let j := fun s => (C s).subtype ∘ B s
  have hC : ∀ s, C s ≤ forms p n s.val ⊓ K s := by
    intro s;unfold C;split <;> simp
  have hli : ∀ s, LinearIndependent (ZMod p) (j s) := by
    intro s
    exact (B s).linearIndependent.map' _ (Submodule.ker_subtype _)
  refine ⟨⟨_,j,?_,fun s i => (hC s ((B s) i).property).1,?_,?_⟩⟩
  · intro s i
    by_contra hh
    apply (hli s).ne_zero i
    have h : j s i ∈ C s := ((B s) i).property
    rwa [show C s = ⊥ by simp [C,hh],Submodule.mem_bot] at h
  · intro s hs
    have h : Submodule.span (ZMod p) (range (j s)) = C s := by
      apply Eq.trans _ (Submodule.map_subtype_top (C s))
      rw [← (B s).span_eq,Submodule.map_span,← Set.range_comp]
    rw [h,show C s = forms p n s.val ⊓ K s from if_pos hs]
    intro f hf
    obtain ⟨g,hg,w,hw,rfl⟩ := Submodule.mem_sup.mp
      (show f ∈ low u p n s.val ⊔ K s from by rw [(hK s).sup_eq_top];trivial)
    exact Submodule.mem_sup.mpr ⟨g,hg,w,⟨((forms p n s.val).add_mem_iff_right
      (low_le hg)).mp hf,hw⟩,rfl⟩
  · intro s I _ i hi a hm
    have hx : (∑ k, a k • j s (i k)) ∈ C s :=
      Submodule.sum_mem _ fun k _ => (C s).smul_mem _ ((B s) (i k)).property
    have hz := Submodule.disjoint_def.mp (hK s).disjoint _ hm (hC s hx).2
    exact Fintype.linearIndependent_iff.mp ((hli s).comp i hi) a hz

namespace Frame
variable (B : Frame u p n t)
abbrev Idx := (s : Slot κ) × B.J s
abbrev Point := B.Idx → ZMod p

def atoms (j : B.Idx) : Word p n := B.b j.1 j.2

def sample (r : ℕ) (x : Data p (n r)) : B.Point := fun j => B.atoms j r x

def loc (j : B.Idx) := j.1.val

omit [Fact p.Prime] in
lemma subset (j : B.Idx) : B.loc j ⊆ t := B.sub j.1 j.2

omit [Fact p.Prime] in
lemma atom_mem (j : B.Idx) : B.atoms j ∈ forms p n (B.loc j) := B.mem _ _

end Frame

end
end PrimitiveInverse
