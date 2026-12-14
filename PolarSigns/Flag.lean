import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
An enriched version of a framed Jordan block. The coefficients are
additive maps of arbitrary abelian groups, not matrices over a field.
-/
namespace PolarSigns

variable {n : ℕ} {A D : Type*} [AddCommGroup A] [AddCommGroup D]
abbrev Vec (n : ℕ) (A : Type*) := Fin n → A
abbrev Coeff (n : ℕ) (A : Type*) [AddCommGroup A] := Fin n → Fin n → (A →+ A)

structure Framed (N : Coeff n A) : Prop where
  upper (i j) (h : j ≤ i) : N i j = 0
  super (i j : Fin n) (h : i.val + 1 = j.val) : N i j = AddMonoidHom.id A

def act (N : Coeff n A) : Vec n A →+ Vec n A where
  toFun x i := ∑ j, N i j (x j)
  map_zero' := by funext i; simp
  map_add' := by intro x y; funext i; simp [Finset.sum_add_distrib]

theorem act_single (N : Coeff n A) (i j : Fin n) (x : A) :
    act N (Pi.single j x) i = N i j x := by
  change ∑ k, N i k ((Pi.single j x : Vec n A) k) = _
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ hk; rw [Pi.single_eq_of_ne hk,map_zero]
  · simp

def pad (r : ℕ) (x : Vec n A) := ∀ i : Fin n, r ≤ i.val → x i = 0

theorem drop {N : Coeff n A} (h : Framed N) (x : Vec n A) (r : ℕ) :
    pad r (act N x) ↔ pad (r+1) x := by
  constructor
  · intro h0
    by_cases hr : r+1 ≤ n
    · refine Nat.decreasingInduction' (P := fun s => pad s x) ?_ hr ?_
      · intro k hk hrk h1 j hj
        by_cases hj' : k+1 ≤ j.val
        · exact h1 j hj'
        let i : Fin n := ⟨k-1,by omega⟩
        have hi : i.val = k-1 := rfl
        have hy := h0 i (by omega)
        change ∑ l, N i l (x l) = 0 at hy
        rw [Finset.sum_eq_single j] at hy
        · rw [h.super i j (by omega)] at hy
          exact hy
        · intro l _ hlj
          by_cases hl : l ≤ i
          · rw [h.upper _ _ hl]; rfl
          · rw [h1 l (by omega),map_zero]
        · simp
      · intro i hi; omega
    · intro i hi; omega
  · intro hx i hi
    change ∑ j, N i j (x j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ≤ i
    · rw [h.upper _ _ hj]; rfl
    · rw [hx j (by omega),map_zero]

def Inter (N : Coeff n A) (M : Coeff n D) (f : Vec n A →+ Vec n D) :=
  ∀ x, f (act N x) = act M (f x)

theorem upper_image {N : Coeff n A} {M : Coeff n D} {f : Vec n A →+ Vec n D}
    (h : Framed N) (k : Framed M) (hf : Inter N M f)
    (r : ℕ) (x : Vec n A) (hx : pad r x) : pad r (f x) := by
  induction r generalizing x with
  | zero =>
    have hz : x = 0 := funext fun i => hx i (Nat.zero_le _)
    rw [hz,map_zero]
    exact fun _ _ => rfl
  | succ r ih =>
    rw [← drop k,← hf]
    exact ih _ ((drop h _ _).mpr hx)

theorem upper_entry {N : Coeff n A} {M : Coeff n D} {f : Vec n A →+ Vec n D}
    (h : Framed N) (k : Framed M) (hf : Inter N M f)
    (i j : Fin n) (lt : j < i) (x : A) : f (Pi.single j x) i = 0 := by
  apply upper_image h k hf (j.val+1) _ _ i lt
  intro t ht
  rw [Pi.single_eq_of_ne (show t ≠ j by omega)]

theorem invertible_shift {N : Coeff n A} (h : Framed N) [Finite A] :
    Function.Bijective ((AddMonoidHom.id _ + act N) : Vec n A →+ Vec n A) := by
  apply Function.Injective.bijective_of_finite
  rw [injective_iff_map_eq_zero]
  intro x hx
  have ne : act N x = -x := eq_neg_of_add_eq_zero_left
    (by rw [add_comm]; exact hx)
  have ht : pad 0 x := by
    refine Nat.decreasingInduction' (P := fun s => pad s x) ?_ (Nat.zero_le n) ?_
    · intro k _ _ hk i hi
      have hz := (drop h x k).mpr hk i hi
      simpa [ne] using hz
    · intro i hi; omega
  exact funext fun i => ht i (Nat.zero_le _)

end PolarSigns
