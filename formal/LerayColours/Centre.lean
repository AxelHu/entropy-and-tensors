import LerayColours.Restricted
import LerayColours.Extremal

/-! For two or more central labels it suffices to authorize only those labels. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

namespace Example

variable {r b : ℕ} {i j : Fin r} {x : G r b} {S : Finset (G r b)}

lemma two_centres (hn : i ≠ j) (hi : (i,0) ∉ S) (hj : (j,0) ∉ S) : S ∈ K r b := by
  rintro (h|⟨a,_,h⟩)
  · exact hi (h (inC.mpr rfl))
  by_cases he : i = a
  · subst a
    exact hj (h (inE.mpr (.inl ⟨fun e => hn (congrArg Prod.fst e.symm),rfl⟩)))
  exact hi (h (inE.mpr (.inl ⟨fun e => he (congrArg Prod.fst e),rfl⟩)))

theorem centre (hr : 2 ≤ r) (b : ℕ) : allowed (K r b) (C r b) = shell (G r b) := by
  ext s
  constructor
  · intro hs he
    have ht : s ∈ one (K r b) := by
      rcases hs with hs|⟨_,_,hs⟩
      · exact .inl hs
      exact after_erase hs
    exact full (he ▸ ht)
  intro he
  obtain ⟨⟨i,v⟩,hh⟩ := not_forall.mp (mt eq_univ_of_forall he)
  by_cases hv : v = 0
  · subst v
    have hne : ∃ j : Fin r, i ≠ j := by
      by_cases ho : i = ⟨0,by omega⟩
      · exact ⟨⟨1,by omega⟩,by rw [ho]; intro e; exact Nat.zero_ne_one (congrArg Fin.val e)⟩
      exact ⟨_,ho⟩
    obtain ⟨j,hn⟩ := hne
    exact .inr ⟨(j,0),inC.mpr rfl,two_centres hn
      (fun h => hh (mem_of_mem_erase h)) (notMem_erase _ _)⟩
  exact .inr ⟨(i,0),inC.mpr rfl,accepted hv (notMem_erase _ _) (fun h => hh (mem_of_mem_erase h))⟩

theorem centre_sharp (k : Type*) [Field k] {d : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hd : r + b = d+2) (hn : n+1 < r*(d+3-r)) :
    Lower (K r b) ∧ Regular k (K r b) d ∧ ¬Regular k (allowed (K r b) (C r b)) n := by
  obtain ⟨h,h'⟩ := example_reg k (show 1 ≤ r by omega) hb hd
  refine ⟨h,h',?_⟩
  rw [centre hr]
  have he : Fintype.card (G r b) = r*(d+3-r) := by
    rw [show d+3-r = b+1 by omega]
    simp [G]
  exact boundary_class (n:=r*(d+3-r)-1) k (by omega) (by omega)

#print axioms centre_sharp

end Example

end LerayColours
