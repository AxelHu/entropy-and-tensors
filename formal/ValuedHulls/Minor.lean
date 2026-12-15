import ValuedHulls.Bound

/-! An initial determinant whose coefficient has the product of the column maxima
cannot satisfy the original bound after a strict improvement. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B K Γ : Type*} [Fintype B] [DecidableEq B] [Field K]
  [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}

variable {a : Γ} {n : ℕ}

lemma no_gain (M : Matrix B B K[X]) (A : Matrix B B K) (m : B → ℕ) (b : B → Γ)
    (hp : 0 < a) (hc : Cap ν (n * Fintype.card B) (a ^ Fintype.card B) M.det)
    (hm : ∀ i, m i ≤ n) (hb : ∀ i, 0 < b i)
    (he : ∀ j i, Begins (M i j) (m j) (A i j)) (hd : ν A.det = ∏ j, b j)
    (hg : (∀ i, m i = n) → (∀ i, a ≤ b i) ∧ ∃ j, a < b j) : False := by
  have ht : (∑ _j : B, n) = n * Fintype.card B := by
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  have eq : ν (M.det.coeff (∑ j, m j)) = ∏ j, b j :=
    (congrArg ν (Begins.det (fun i j => he j i))).trans hd
  by_cases h : ∀ i, m i = n
  · obtain ⟨hl,j,hj⟩ := hg h
    have hlt : (∏ _i : B, a) < ∏ i, b i :=
      prod_lt_prod (fun i _ => hp) (fun i _ => hl i) ⟨j,mem_univ _,hj⟩
    rw [prod_const,card_univ] at hlt
    have hsum : (∑ i, m i) = n * Fintype.card B := (sum_congr rfl (fun i _ => h i)).trans ht
    rw [hsum] at eq
    exact hlt.not_ge (eq ▸ hc.2)
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hsmall : (∑ j, m j) < n * Fintype.card B :=
    (Finset.sum_lt_sum (fun j _ => hm j) ⟨i,mem_univ _,lt_of_le_of_ne (hm i) hi⟩).trans_eq ht
  rw [hc.1 _ hsmall,ν.map_zero] at eq
  exact (Finset.prod_pos (s:=univ) (fun i _ => hb i)).ne eq

def minor {R : Type*} [CommRing R] (p : R) (M : Matrix B B R) (S : Finset B) :=
  Matrix.of fun i j => if j ∈ S then M i j else if i = j then p else 0

omit [Fintype B] in
@[simp] lemma minor_val {R : Type*} [CommRing R] (p : R) (M : Matrix B B R)
    (S : Finset B) (i j) :
    minor p M S i j = if j ∈ S then M i j else if i = j then p else 0 := rfl

end ValuedHulls
