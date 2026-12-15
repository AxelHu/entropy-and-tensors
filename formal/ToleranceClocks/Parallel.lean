import ToleranceClocks.Representatives
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Extension.Linear

/-! Parallel copies of labels retain an interval clock after refining ties. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V W : Type} [DecidableEq V] [Fintype W] {A B : Finset V}
  {S : Finset W} {f : W → V} {u : W → ℕ}

def cap (f : W → V) (u : W → ℕ) (A B : Finset V) (S : Finset W) :=
  univ.filter fun x => f x ∈ B ∧ (f x ∈ A → x ∈ tails f u A S)

lemma rep_interval (hu : Function.Injective u) (ha : A ⊆ S.image f)
    (B : Finset V) (T : Finset W) :
    ((A ⊆ T.image f ∧ T.image f ⊆ B) ∧ tails f u A T = tails f u A S) ↔
      firsts f u A S ⊆ T ∧ T ⊆ cap f u A B S := by
  constructor
  · rintro ⟨⟨_,hb⟩,he⟩
    refine ⟨from_tails hu he,?_⟩
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,hb (mem_image_of_mem _ hx),?_⟩
    intro h
    rw [← he]
    exact mem_filter.mpr ⟨mem_univ _,h,x,hx,rfl,le_rfl⟩
  rintro ⟨h1,h2⟩
  refine ⟨⟨?_,?_⟩,Subset.antisymm ?_ ?_⟩
  · intro i hi
    obtain ⟨x,hx,e⟩ := early u ha hi
    exact mem_image.mpr ⟨x,h1 hx,e⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (h2 hx)).2.1
  · intro x hx
    obtain ⟨_,hA,y,hy,he,hl⟩ := mem_filter.mp hx
    have ht := (mem_filter.mp (h2 hy)).2.2 (he.symm ▸ hA)
    obtain ⟨_,_,z,hz,e,t⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,hA,z,hz,e.trans he,t.trans hl⟩
  intro x hx
  obtain ⟨_,hA,y,hy,he,hl⟩ := mem_filter.mp hx
  obtain ⟨z,hz,e⟩ := early u ha hA
  have hle := (mem_firsts.mp hz).2.2 y hy (he.trans e.symm)
  exact mem_filter.mpr ⟨mem_univ _,hA,z,h1 hz,e,hle.trans hl⟩

def stamp (c : Clock V) (f : W → V) (u : W → ℕ) (S : Finset W) :
    Lex (ℕ × LinearExtension (Finset W)) :=
  toLex (c.score (S.image f),toLinearExtension (tails f u (c.lo (c.score (S.image f))) S))

lemma stamp_mono (c : Clock V) (f : W → V) (u : W → ℕ) : Monotone (stamp c f u) := by
  intro S T h
  apply Prod.Lex.le_iff.mpr
  rcases (c.mono (image_mono f h)).lt_or_eq with he|he
  · exact .inl he
  refine .inr ⟨he,?_⟩
  simp only [stamp,ofLex_toLex,he]
  exact toLinearExtension.monotone (tails_mono f u _ h)

lemma stamp_eq (c : Clock V) (f : W → V) (u : W → ℕ) (T S : Finset W) :
    stamp c f u T = stamp c f u S ↔ c.score (T.image f) = c.score (S.image f) ∧
      tails f u (c.lo (c.score (S.image f))) T = tails f u (c.lo (c.score (S.image f))) S := by
  rw [stamp,stamp,toLex_inj,Prod.mk.injEq]
  apply and_congr_right
  intro he
  rw [he]
  rfl

end ToleranceClocks
