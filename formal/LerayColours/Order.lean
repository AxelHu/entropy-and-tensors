import LerayColours.Rectangle
import LerayColours.Basis

/-! Put one block before the other. The total sign then splits by the usual Koszul rule. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

variable [Fintype V] {X Y Z : Finset V}

namespace Arrow

def index (X : Finset V) (x : V) :=
  (Fintype.equivFin V x).val + if x ∈ X then 0 else Fintype.card V

lemma early {x y : V} (hx : x ∈ X) (hy : y ∉ X) : index X x < index X y := by
  have := (Fintype.equivFin V x).isLt
  simp only [index,if_pos hx,if_neg hy]
  omega

def block (X : Finset V) : Arrow V k :=
  byIndex (index X) (by
    intro x y e
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · exact (Fintype.equivFin V).injective (Fin.ext (by simpa [index,hx,hy] using e))
    · exact ((early hx hy).ne e).elim
    · exact ((early hy hx).ne e.symm).elim
    exact (Fintype.equivFin V).injective (Fin.ext (by simpa [index,hx,hy] using e)))


lemma first {x : V} (hx : x ∈ s) (hs : s ⊆ X) (ht : Disjoint t X) :
    (block X : Arrow V k).c (s ∪ t) x = eps k t * (block X : Arrow V k).c s x := by
  have h : Disjoint s t := disjoint_left.mpr (fun _ hy hy' => disjoint_left.mp ht hy' (hs hy))
  change (∏ y ∈ s ∪ t, if index X x < index X y then (-1 : k) else 1) = _
  rw [prod_union h]
  have e (y) (hy : y ∈ t) := early (hs hx) (disjoint_left.mp ht hy)
  rw [show (∏ y ∈ t, if index X x < index X y then (-1 : k) else 1) =
    eps k t from by unfold eps; rw [←prod_const]; exact prod_congr rfl (fun y hy => if_pos (e y hy))]
  rw [mul_comm]
  rfl

lemma last {x : V} (hx : x ∈ t) (hs : s ⊆ X) (ht : Disjoint t X) :
    (block X : Arrow V k).c (s ∪ t) x = (block X : Arrow V k).c t x := by
  have h : Disjoint s t := disjoint_left.mpr (fun _ hy hy' => disjoint_left.mp ht hy' (hs hy))
  change (∏ y ∈ s ∪ t, if index X x < index X y then (-1 : k) else 1) = _
  rw [prod_union h,prod_eq_one (s:=s) (fun _ hy =>
    if_neg (not_lt.mpr (early (hs hy) (disjoint_left.mp ht hx)).le)),one_mul]
  rfl

end Arrow

end LerayColours
