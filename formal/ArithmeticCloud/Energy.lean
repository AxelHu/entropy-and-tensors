import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Cauchy--Schwarz in the counting form used below. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


variable {α β : Type*} [DecidableEq β]

def collisions (D : Finset α) (f : α → β) :=
  (D ×ˢ D).filter fun z => f z.1 = f z.2

theorem collision_budget (D : Finset α) (f : α → β) :
    D.card^2 ≤ (D.image f).card * (collisions D f).card := by
  let S := D.image f
  let E := collisions D f
  have h1 : ∑ t ∈ S, (D.filter fun x => f x = t).card = D.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    exact fun x h => mem_image_of_mem _ h
  have h2 : ∑ t ∈ S, (E.filter fun p => f p.1 = t).card = E.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    exact fun p h => mem_image_of_mem _ (mem_product.mp (mem_filter.mp h).1).1
  have h3 (t : β) : (E.filter fun p => f p.1 = t).card =
      (D.filter fun x => f x = t).card ^ 2 := by
    rw [sq, ← card_product]
    congr 1
    ext ⟨x,y⟩
    simp only [E, collisions, mem_filter, mem_product]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩, h.1.1.2,h.1.2.symm.trans h.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.1.2.trans h.2.2.symm⟩,h.1.2⟩⟩
  simp_rw [h3] at h2
  change D.card^2 ≤ S.card * E.card
  rw [← h1,← h2]
  simpa using (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun t => (D.filter fun x => f x = t).card))

theorem lower_fibres {D : Finset α} {T : Finset β} {f : α → β} {m : ℕ}
    (h : ∀ t ∈ T, m ≤ (D.filter fun x => f x = t).card) :
    T.card*m ≤ D.card := by
  have he := sum_le_sum h
  rw [sum_card_fiberwise_eq_card_filter, sum_const, smul_eq_mul] at he
  exact he.trans (card_filter_le _ _)

end ArithmeticCloud
