import GuardedDuality.Selector
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Counting the exact local bill -/
namespace GuardedDuality.Channel.Chart
open scoped Classical
open Role
noncomputable section

variable {α I : Type} {C : ℕ} (c : Chart α I C) [Fintype I]

def takers (x y : α) : Finset (Vertex α I) :=
  insert (.inl y) (insert (.inl x) (Finset.univ.image Sum.inr))

def bills (x y : α) : Finset c.Edge :=
  (takers (I := I) x y).sigma (fun _ => Finset.univ)

def line : Finset c.Role := Finset.univ.image c.sel

lemma line_size : c.line.card = Fintype.card I := by
  rw [line,Finset.card_image_of_injective _ (show Function.Injective c.sel from
    fun _ _ h => Sum.inr.inj (Role.node.inj h)),Finset.card_univ]

lemma price {x y : α} (ne : y ≠ x) (unit : c.key y = 1) :
    (c.line.card + 2 : ℝ) * C - ((c.bills x y).card + Fintype.card I) = c.key x + 1 := by
  have b : (c.bills x y).card = (C-1) + ((C-c.key x) + Fintype.card I * (C-1)) := by
    rw [bills,takers,Finset.card_sigma,Finset.sum_insert (by simp [ne]),
      Finset.sum_insert (by simp),Finset.sum_image (by exact Sum.inr_injective.injOn)]
    have eq (v : Vertex α I) : (Finset.univ : Finset (Fin (C-c.cost v))).card = C-c.cost v := by simp
    simp only [eq]
    simp [cost,unit]
  rw [c.line_size,b]
  push_cast [Nat.cast_sub c.one, Nat.cast_sub (c.cap x)]
  ring

lemma bill_inside {x y : α} {e : c.Edge} (he : e ∈ c.bills x y) :
    node e.1 ∈ {c.old y} ∪ {c.old x} ∪ (c.line : Set c.Role) := by
  have h := (Finset.mem_sigma.mp he).1
  simp [takers] at h
  rcases h with h | h | ⟨i,h⟩
  · simp [h,old]
  · simp [h,old]
  · right; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [← h]; rfl⟩

end
end GuardedDuality.Channel.Chart
