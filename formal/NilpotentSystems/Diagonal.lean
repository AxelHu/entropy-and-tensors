import NilpotentSystems.Majority

/-! A four-term witness forces three times every diagonal second difference to vanish. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {X A : Type} [AddCommGroup X] [AddCommGroup A] {P : X → A}

lemma triple {a b c d : A} (he : (c-b)-(b-a) = (d-c)-(c-b))
    (h : (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ d = 0) ∨
      (a = 0 ∧ c = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 0)) :
    (3:ℕ) • ((c-b)-(b-a)) = 0 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · simp
  · calc
      _ = ((c-0)-(0-0)) - ((0-c)-(c-0)) := by abel
      _ = 0 := sub_eq_zero.mpr he
  · rw [he]
    calc
      _ = ((0-0)-(0-b)) - ((0-b)-(b-0)) := by abel
      _ = 0 := sub_eq_zero.mpr he.symm
  · rw [he];simp

lemma diagonal [Fintype X] (hp : Poly 2 P) (hm : 1/2 < mass P) (h y : X) :
    (3:ℕ) • diff (diff P h) h y = 0 := by
  have ht := poly_succ.mp (poly_succ.mp hp h) h
  rw [Poly] at ht
  obtain ⟨x,hx⟩ := crowded hm h (h+h) (h+h+h)
  rw [← add_assoc,show x+(h+h+h)=x+h+h+h by abel] at hx
  rw [ht y x]
  exact triple (ht x (x+h)) (crowded_four hx)

lemma polarize (P : X → A) (h k x : X) :
    diff (diff P (h+k)) (h+k) (x-k) = diff (diff P h) h (x+k) +
      diff (diff P k) k (x-k) + (2:ℕ) • diff (diff P h) k x := by
  simp only [diff]
  rw [show x-k+(h+k)=x+h by abel,show x+h+(h+k)=x+k+h+h by abel,
    sub_add_cancel,show x+k+h=x+h+k by abel]
  abel

lemma six_mixed [Fintype X] (hp : Poly 2 P) (hm : 1/2 < mass P) (h k x : X) :
    (6:ℕ) • diff (diff P h) k x = 0 := by
  have e := diagonal hp hm (h+k) (x-k)
  rw [polarize,smul_add,smul_add,diagonal hp hm,diagonal hp hm,zero_add,zero_add,
      smul_smul] at e
  exact e

end NilpotentSystems
