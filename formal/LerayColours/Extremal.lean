import LerayColours.Construction

/-! Every proper subset becomes a face after at most one deletion; the full set does not. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

namespace Example

variable {r b : ℕ} {i j : Fin r} {x : G r b} {S : Finset (G r b)}

lemma accepted {v : Fin (b+1)} (hv : v ≠ 0) (hm : (i,0) ∉ S) (hv' : (i,v) ∉ S) :
    S ∈ K r b := by
  rintro (h|⟨j,_,h⟩)
  · exact hm (h (inC.mpr rfl))
  by_cases he : i = j
  · subst j
    exact hv' (h (inE.mpr (.inr ⟨rfl,hv⟩)))
  exact hm (h (inE.mpr (.inl ⟨fun e => he (congrArg Prod.fst e),rfl⟩)))

lemma after_erase {P : Family (G r b)} (h : S.erase x ∈ P) : S ∈ one P := by
  by_cases he : x ∈ S
  · exact .inr ⟨x,he,h⟩
  exact .inl (by rwa [erase_eq_of_notMem he] at h)

lemma hole (hb : 1 ≤ b) (he : S ≠ univ) : S ∈ one (K r b) := by
  obtain ⟨⟨i,v⟩,hh⟩ := not_forall.mp (mt eq_univ_of_forall he)
  by_cases hv : v = 0
  · subst v
    let w : Fin (b+1) := ⟨1,by omega⟩
    have hw : w ≠ 0 := by intro h; have := congrArg Fin.val h; exact Nat.one_ne_zero this
    exact after_erase (accepted hw (fun e => hh (mem_of_mem_erase e)) (notMem_erase _ _))
  exact after_erase (accepted hv (notMem_erase _ _) (fun e => hh (mem_of_mem_erase e)))

lemma full : univ ∉ one (K r b) := by
  rintro (h|⟨⟨i,v⟩,_,h⟩)
  · exact h (.inl (subset_univ _))
  by_cases hv : v = 0
  · subst v
    refine h (.inr ⟨i,mem_univ _,?_⟩)
    intro y hy
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    simp at hy
  apply h
  left
  intro y hy
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  rintro rfl
  exact hv (inC.mp hy)

theorem tolerance (r : ℕ) (hb : 1 ≤ b) : one (K r b) = shell (G r b) := by
  ext s
  exact ⟨fun h he => full (he ▸ h),fun h => hole hb h⟩

end Example

end LerayColours
