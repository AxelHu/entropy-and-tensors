import NullWindow.Spaces

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


/-- Data for a collection of lines with bounded nonnegative integer slopes. -/
structure Lines (ι : Type) (l : ℕ) where
  width : ι → ℕ
  size : ι → ℕ
  hi : ∀ i, width i ≤ l
  base : ∃ i, width i = 0
  pair : ∃ i j, width i ≠ width j

namespace Lines
variable (A : Lines ι l)

def line (j : ℕ) (i : ι) : ℤ := A.size i - (j : ℤ)*A.width i

structure Race (j : ℕ) where
  first : ι
  next : ι
  different : A.width first ≠ A.width next
  winner : ∀ i, A.line j i ≤ A.line j first
  runner : ∀ i, i ≠ first → A.line j i ≤ A.line j next

variable [Fintype ι]

omit [Fintype ι] in
lemma rival (i : ι) : ∃ j, A.width i ≠ A.width j := by
  obtain ⟨h,k,hh⟩ := A.pair
  by_cases e : A.width i = A.width h
  · exact ⟨k, fun h => hh (e.symm.trans h)⟩
  exact ⟨h,e⟩

theorem race_exists (hs : ∀ j x y, x ≠ y → A.width x = A.width y →
    ∃ z u, A.width z ≠ A.width x ∧ A.line j x + A.line j y ≤ A.line j z + A.line j u)
    (j : ℕ) : Nonempty (A.Race j) := by
  obtain ⟨x,_⟩ := A.base
  obtain ⟨w,_,hw⟩ := exists_max_image univ (A.line j) ⟨x,mem_univ _⟩
  have hwa (i : ι) := hw i (mem_univ i)
  obtain ⟨y,hy⟩ := A.rival w
  obtain ⟨v,hv,hm⟩ := exists_max_image (univ.filter fun v => A.width w ≠ A.width v)
    (A.line j) ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  refine ⟨w,v,(mem_filter.mp hv).2,hwa,?_⟩
  intro i hi
  by_cases he : A.width w = A.width i
  · obtain ⟨z,u,hz,hh⟩ := hs j w i hi.symm he
    have h1 := hm z (mem_filter.mpr ⟨mem_univ _,hz.symm⟩)
    have h2 := hwa u
    omega
  exact hm i (mem_filter.mpr ⟨mem_univ _,he⟩)

end Lines


end BilinearMoments
end
