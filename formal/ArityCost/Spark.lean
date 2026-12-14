import ArityCost.Split
import ArityCost.Reserve

/-! A common pivot, with one spare slot read from each side, makes
the spare diagonal a unit. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

lemma unit_back (hp : p.Prime) (i : Fin n) (S : Finset (Slots m))
    (x : Slots m → h.space p) (r : Rows m n)
    (u : ∀ s ∉ S, ¬dv p 1 (((x s).2 i r).val:ℤ))
    (k : ∀ j, j ≠ r → ∃ s ∉ S, dv p 1 (((x s).2 i j).val:ℤ)) :
    ¬dv p 1 (h.back i S x) := by
  have a : ¬dv p 1 (∏ s, h.tooth i S x r s) := by
    have w (s) : ¬dv p ((fun _ : Slots m => 0) s + 1) (h.tooth i S x r s) := by
      by_cases b : s ∈ S
      · simpa [tooth,b,dv] using (show ¬(p:ℤ) ∣ 1 from by exact_mod_cast hp.not_dvd_one)
      simpa [tooth,b] using u s b
    simpa using low_product hp _ _ w univ
  have b : dv p 1 (∑ j ∈ univ.erase r, ∏ s, h.tooth i S x j s) := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨s,hs,g⟩ := k _ (mem_erase.mp hj).1
    have w : dv p 1 (h.tooth i S x j s) := by simpa [tooth,hs] using g
    exact Dvd.dvd.trans w (dvd_prod_of_mem (h.tooth i S x j) (mem_univ _))
  intro y
  rw [back,←add_sum_erase _ _ (mem_univ r)] at y
  have g := y.sub b
  rw [add_sub_cancel_right] at g
  exact a g

lemma spare_unit (i : Fin n) (z : Rows m n → ℤ) (r : Rows m n) :
    dv p 1 (((h.embed i p z).2 i r).val:ℤ) ↔ dv p 1 (z r) := by
  have v : 1 ≤ 2*(m*b) := by have := Nat.mul_pos h.pos h.base;omega
  change dv p 1 (((if i = i then (z r : Cyc p (2*(m*b))) else 0).val):ℤ) ↔ _
  rw [if_pos rfl]
  have g : dv p (2*(m*b)) (z r - (((z r : Cyc p (2*(m*b))).val):ℤ)) := by
    rw [←dv.cast,Int.cast_sub,dv.uncast,sub_self]
  exact ⟨fun y => by simpa only [sub_add_cancel] using (g.weaken v).add y,
    fun y => by simpa only [sub_sub_cancel] using y.sub (g.weaken v)⟩

end Scale

end
end ArityCost
