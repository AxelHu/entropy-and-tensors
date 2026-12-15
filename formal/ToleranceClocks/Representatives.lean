import ToleranceClocks.Build

/-! Each required label is paid for only by its earliest representative. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V W : Type} [DecidableEq V] {A B : Finset V} {S T : Finset W}
  {f : W → V} {u : W → ℕ}

def firsts (f : W → V) (u : W → ℕ) (A : Finset V) (S : Finset W) :=
  S.filter fun x => f x ∈ A ∧ ∀ y ∈ S, f y = f x → u x ≤ u y

lemma early (u : W → ℕ) {i : V} (h : A ⊆ S.image f) (hi : i ∈ A) :
    ∃ x ∈ firsts f u A S, f x = i := by
  obtain ⟨x,hx,he⟩ := mem_image.mp (h hi)
  obtain ⟨y,hy,hm⟩ := exists_min_image (S.filter fun y => f y = i) u
    ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  obtain ⟨hy,hye⟩ := mem_filter.mp hy
  exact ⟨y,mem_filter.mpr ⟨hy,hye.symm ▸ hi,fun z hz he =>
    hm _ (mem_filter.mpr ⟨hz,he.trans hye⟩)⟩,hye⟩

lemma count_firsts (hu : Function.Injective u) (f : W → V) (A : Finset V) (S : Finset W) :
    #(firsts f u A S) ≤ #A := by
  have hh : Set.InjOn f ↑(firsts f u A S) := by
    intro x hx y hy e
    obtain ⟨hx,_,h⟩ := mem_filter.mp hx
    obtain ⟨hy,_,h'⟩ := mem_filter.mp hy
    exact hu (le_antisymm (h _ hy e.symm) (h' _ hx e))
  rw [← card_image_of_injOn hh]
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hy).2.1

lemma mem_firsts {x : W} : x ∈ firsts f u A S ↔
    x ∈ S ∧ f x ∈ A ∧ ∀ y ∈ S, f y = f x → u x ≤ u y := mem_filter

variable [Fintype W]

def tails (f : W → V) (u : W → ℕ) (A : Finset V) (S : Finset W) :=
  univ.filter fun x => f x ∈ A ∧ ∃ y ∈ S, f y = f x ∧ u y ≤ u x

lemma tails_mono (f : W → V) (u : W → ℕ) (A : Finset V) : Monotone (tails f u A) := by
  intro S T h x hx
  obtain ⟨_,hA,y,hy,he,hle⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,hA,y,h hy,he,hle⟩

lemma from_tails (hu : Function.Injective u) (he : tails f u A T = tails f u A S) :
    firsts f u A S ⊆ T := by
  intro x hx
  obtain ⟨hx,ha,h⟩ := mem_firsts.mp hx
  have hs : x ∈ tails f u A S :=
    mem_filter.mpr ⟨mem_univ _,ha,x,hx,rfl,le_rfl⟩
  rw [← he] at hs
  obtain ⟨_,_,y,hy,hx',hu'⟩ := mem_filter.mp hs
  have ht : y ∈ tails f u A T :=
    mem_filter.mpr ⟨mem_univ _,hx'.symm ▸ ha,y,hy,rfl,le_rfl⟩
  rw [he] at ht
  obtain ⟨_,_,z,hz,hy',hv'⟩ := mem_filter.mp ht
  have e := hu (le_antisymm ((h z hz (hy'.trans hx')).trans hv') hu')
  exact e.symm ▸ hy

end ToleranceClocks
