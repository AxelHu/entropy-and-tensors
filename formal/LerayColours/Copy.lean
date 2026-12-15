import LerayColours.ChartVan
import LerayColours.Pivot

/-! Unused labels are cone points; regularity survives renaming to any larger ground set. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {k : Type*} [Field k]
  {P : Family V} {n d : ℕ}

namespace Chart
variable (c : Chart V W)

def copy (P : Family V) : Family W := {s | c.undo s ∈ P}

omit [DecidableEq V] [DecidableEq W] in
lemma sub {s t : Finset W} (h : s ⊆ t) : c.undo s ⊆ c.undo t :=
  fun _ hv => mem_preimage.mpr (h (mem_preimage.mp hv))

omit [DecidableEq V] [DecidableEq W] in
lemma upper (hp : Upper P) : Upper (c.copy P) :=
  fun _ _ hs e => hp (c.sub hs) e

omit [DecidableEq V] in
lemma toggle {x : W} (hx : ∀ y, c.e y ≠ x) {X : Finset W} (h : x ∈ X) :
    Toggle (c.copy P ∩ box X) x := by
  intro s
  have he : c.undo (insert x s) = c.undo s := by ext y; simp [undo,hx]
  simp [copy,he,insert_subset_iff,h]

lemma rep {X : Finset W} (h : c.B = ∅) (hx : ∀ x ∈ X, ∃ y, c.e y = x) :
    c.copy P ∩ box X = c.push (P ∩ box (c.undo X)) := by
  ext s
  constructor
  · rintro ⟨hs,hs'⟩
    refine ⟨c.undo s,⟨hs,c.sub hs'⟩,?_⟩
    rw [lift,h,union_empty]
    ext x
    constructor
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_map.mp he
      exact mem_preimage.mp hy
    intro he
    obtain ⟨y,rfl⟩ := hx _ (hs' he)
    exact mem_map.mpr ⟨y,mem_preimage.mpr he,rfl⟩
  rintro ⟨t,⟨hp,ht⟩,rfl⟩
  refine ⟨show c.undo (c.lift t) ∈ P by rwa [inverse],?_⟩
  rw [mem_box,lift,h,union_empty]
  intro x h'
  obtain ⟨y,hy,rfl⟩ := mem_map.mp h'
  exact mem_preimage.mp (ht hy)

lemma regular (h : c.B = ∅) (hp : Upper P) (hr : Regular k P d) :
    Regular k (c.copy P) d := by
  intro X
  by_cases hx : ∀ x ∈ X, ∃ y, c.e y = x
  · rw [c.rep h hx]
    intro a n hn
    have hv := c.up a (hr (c.undo X) (c.pull a) n hn)
    rwa [h,card_empty,add_zero] at hv
  push Not at hx
  obtain ⟨x,hx,he⟩ := hx
  exact Toggle.bound ((c.upper hp).middle.inter (Lower.box X).middle) (c.toggle he hx) k d

lemma descend [Fintype V] [Fintype W] (h : Bound k (c.push P) d) (hd : d < n+#c.B)
    (a : Arrow V k) : Van a P n :=
  (c.down Arrow.ordinary (h _ _ hd)).change a

end Chart

end LerayColours
