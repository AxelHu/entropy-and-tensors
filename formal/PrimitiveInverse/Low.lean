import BiasSpectrum.Field

/-! Homogeneous sequences of forms. Mod out by products on proper
disjoint supports and by equality on a large set. We never need to
equip an ultraproduct with a measure. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

abbrev Word (p : ℕ) (n : ℕ → κ → ℕ) := ∀ r, Data p (n r) → ZMod p

lemma multi_mul {m : κ → ℕ} {f g : Data p m → ZMod p} (hf : Multi s f)
    (hg : Multi t g) (hd : Disjoint s t) : Multi (s ∪ t) (f * g) := by
  constructor
  · intro i hi x y z
    rcases Finset.mem_union.mp hi with h|h
    · have hn := Finset.disjoint_left.mp hd h
      simp only [Pi.mul_apply,hf.1 _ h x y z,hg.2 _ hn,add_mul]
    · have hn := Finset.disjoint_right.mp hd h
      simp only [Pi.mul_apply,hg.1 _ h x y z,hf.2 _ hn,mul_add]
  · intro i hi x y
    simp only [Finset.mem_union,not_or] at hi
    simp only [Pi.mul_apply,hf.2 _ hi.1,hg.2 _ hi.2]

def forms (p : ℕ) (n : ℕ → κ → ℕ) (s : Finset κ) : Submodule (ZMod p) (Word p n) where
  carrier := {f | ∀ r, Multi s (f r)}
  zero_mem' := fun _ => ⟨fun _ _ _ _ _ => (zero_add _).symm,fun _ _ _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg r
    constructor
    · intro i hi x y z
      simp only [Pi.add_apply,(hf r).1 i hi x y z,(hg r).1 i hi x y z]
      abel
    · intro i hi x y
      simp only [Pi.add_apply,(hf r).2 i hi,(hg r).2 i hi]
  smul_mem' := by
    intro a f hf r
    constructor
    · intro i hi x y z
      simp only [Pi.smul_apply,(hf r).1 i hi x y z,smul_add]
    · intro i hi x y
      simp only [Pi.smul_apply,(hf r).2 i hi]

variable {f g : Word p n}

lemma forms_at (hf : f ∈ forms p n s) (r : ℕ) : Multi s (f r) := hf r

lemma forms_mul (hf : f ∈ forms p n s) (hg : g ∈ forms p n t) (hd : Disjoint s t) :
    f*g ∈ forms p n (s ∪ t) := fun r => multi_mul (hf r) (hg r) hd

def generators (u : Ultrafilter ℕ) (p : ℕ) (n : ℕ → κ → ℕ) (s : Finset κ) :
    Set (Word p n) :=
  {f | (f ∈ forms p n s ∧ ∀ᶠ r in u, f r = 0) ∨
    ∃ (a b : Finset κ) (g h : Word p n), a.Nonempty ∧ b.Nonempty ∧
      Disjoint a b ∧ a ∪ b = s ∧ g ∈ forms p n a ∧ h ∈ forms p n b ∧ f = g*h}

def low (u : Ultrafilter ℕ) (p : ℕ) (n : ℕ → κ → ℕ) (s : Finset κ) :=
  Submodule.span (ZMod p) (generators u p n s)

lemma low_le : low u p n s ≤ forms p n s := by
  apply Submodule.span_le.mpr
  rintro f (⟨hf,_⟩|⟨a,b,g,h,_,_,hd,rfl,hg,hh,rfl⟩)
  · exact hf
  · exact forms_mul hg hh hd

lemma low_null (hf : f ∈ forms p n s) (hz : ∀ᶠ r in u, f r = 0) : f ∈ low u p n s :=
  Submodule.subset_span (s:=generators u p n s) (Or.inl ⟨hf,hz⟩)

lemma low_product (hs : s.Nonempty) (ht : t.Nonempty) (hd : Disjoint s t)
    (hf : f ∈ forms p n s) (hg : g ∈ forms p n t) : f*g ∈ low u p n (s ∪ t) :=
  Submodule.subset_span (s:=generators u p n (s ∪ t))
    (Or.inr ⟨s,t,f,g,hs,ht,hd,rfl,hf,hg,rfl⟩)

end
end PrimitiveInverse
