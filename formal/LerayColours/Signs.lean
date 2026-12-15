import LerayColours.Arrows

/-! An incidence convention built from a pairwise skew comparison. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

namespace Arrow

def twisted (w : V → V → k) (hn : ∀ x y, w x y ≠ 0)
    (h : ∀ x y, x ≠ y → w x y = -w y x) : Arrow V k where
  c s x := ∏ y ∈ s, w x y
  nz s x _ := prod_ne_zero_iff.mpr (fun y _ => hn x y)
  skew s x y hx hy hxy := by
    rw [← prod_erase_mul s (w x) hy,← prod_erase_mul s (w y) hx,h _ _ hxy]
    ring

def byIndex (f : V → ℕ) (hf : Function.Injective f) : Arrow V k :=
  twisted (fun x y => if f x < f y then -1 else 1)
    (by intro x y; dsimp only; split <;> simp) (by
      intro x y hn
      dsimp only
      rcases lt_or_gt_of_ne (hf.ne hn) with h|h
      · rw [if_pos h,if_neg (not_lt.mpr h.le)]
      rw [if_neg (not_lt.mpr h.le),if_pos h,neg_neg])

def ordinary [Fintype V] : Arrow V k :=
  byIndex (fun x => (Fintype.equivFin V x).val)
    (fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h))

end Arrow

end LerayColours
