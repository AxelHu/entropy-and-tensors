import ClassThree.Score
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card

/-! # Subgroups supported on, or preserving, a subset -/
namespace LocalTriple
open Equiv Equiv.Perm
noncomputable section
open scoped Classical
variable {α : Type*}

def inside (s : Set α) : Subgroup (Perm α) :=
  (ofSubtype (p := fun x => x ∈ s)).range

lemma mem_inside {f : Perm α} {s : Set α} :
    f ∈ inside s ↔ ∀ x ∉ s, f x = x := by
  constructor
  · rintro ⟨g,rfl⟩ x hx
    exact ofSubtype_apply_of_not_mem g hx
  · intro h
    have hp (x : α) : f x ∈ s ↔ x ∈ s := by
      by_cases hx : x ∈ s
      · exact ⟨fun _ => hx,fun _ => by
          by_contra hn
          have e : f x = x := f.injective (h (f x) hn)
          exact hn (e.symm ▸ hx)⟩
      · rw [h x hx]
    exact ⟨f.subtypePerm hp,ofSubtype_subtypePerm hp (fun x hx => by
      by_contra hn; exact hx (h x hn))⟩

lemma size_inside [Finite α] (s : Set α) : Nat.card (inside s) = s.ncard.factorial := by
  letI := Fintype.ofFinite s
  calc
    _ = Nat.card (Perm s) := Nat.card_range_of_injective ofSubtype_injective
    _ = _ := by rw [Nat.card_eq_fintype_card,Fintype.card_perm,←Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]

def preserve (s : Set α) : Subgroup (Perm α) where
  carrier := {f | ∀ x, f x ∈ s ↔ x ∈ s}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {f g} hf hg x => (hf (g x)).trans (hg x)
  inv_mem' := fun {f} hf x => by simpa using (hf (f⁻¹ x)).symm

lemma mem_preserve {f : Perm α} {s : Set α} :
    f ∈ preserve s ↔ ∀ x, f x ∈ s ↔ x ∈ s := Iff.rfl

lemma le_preserve (s : Set α) : inside s ≤ preserve s := by
  rintro _ ⟨g,rfl⟩
  apply mem_preserve.mpr
  intro x
  by_cases hx : x ∈ s
  · rw [ofSubtype_apply_of_mem g hx]
    exact ⟨fun _ => hx,fun _ => (g ⟨x,hx⟩).property⟩
  · rw [ofSubtype_apply_of_not_mem g hx]

lemma le_preserve_compl (s : Set α) : inside sᶜ ≤ preserve s := by
  intro f hf
  exact mem_preserve.mpr fun x =>
    not_iff_not.mp (mem_preserve.mp (le_preserve sᶜ hf) x)

lemma inside_le {s t : Set α} (h : s ⊆ t) : inside s ≤ inside t := by
  intro f hf
  exact mem_inside.mpr fun x hx => mem_inside.mp hf x (fun h' => hx (h h'))

lemma fixes_other {a b : α} {f : Perm α}
    (hs : f ∈ preserve {a,b}) (ha : f a = a) : f b = b := by
  have hb : f b = a ∨ f b = b := (mem_preserve.mp hs b).mpr (by simp)
  rcases hb with hb|hb
  · rw [f.injective (hb.trans ha.symm),ha]
  · exact hb

end
end LocalTriple
