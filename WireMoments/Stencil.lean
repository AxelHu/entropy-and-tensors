import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Local verification conditions for the pentagon chain.
No assumption about the number of solutions to a linear system,
or about any contraction value, enters the stencil. -/
namespace WireMoments

variable {I K : Type*}
def Pair (P : Equiv.Perm I) (a b : I) := P a=b ∧ P b=a
def Triple (P : Equiv.Perm I) (a b c : I) := P a=b ∧ P b=c ∧ P c=a
def Hits {m : ℕ} (P : Equiv.Perm I) (base : Fin m → I) :=
  ∀ i, ∃ k j, (P^[k]) i = base j

structure Stencil (I : Type*) [Fintype I] (n : ℕ) where
  size : Fintype.card I = 3*n+5
  T : Equiv.Perm I
  S : Equiv.Perm I
  R : Equiv.Perm I
  W : Equiv.Perm I
  a : I
  b : I
  c : I
  A : ℕ → I
  B : ℕ → I
  C : ℕ → I
  s : I
  distinct : a≠b ∧ b≠c ∧ a≠c
  coreT : Triple T a b c
  coreR : Triple R a b c
  fixed : ∀ i, i≠a → i≠b → i≠c → T i=i
  ta : ∀ i, i≤n → T (A i)=A i
  tb : ∀ i, i≤n → T (B i)=B i
  tc : ∀ i, i<n → T (C i)=C i
  labels : ∀ e, e=a ∨ e=b ∨ e=c ∨
    (∃ i, i≤n ∧ e=A i) ∨ (∃ i, i≤n ∧ e=B i) ∨ (∃ i, i<n ∧ e=C i)
  link : ∀ i, i<n → Pair R (A i) (C i)
  tail : R (A n)=B 0
  follow : ∀ i, i<n → R (B i)=B (i+1)
  side : ∀ i, i<n →
    (Triple S (A i) (B i) (A (i+1)) ∧ Pair W (B i) (C i)) ∨
    (Triple W (A i) (B i) (A (i+1)) ∧ Pair S (B i) (C i))
  entry : (Even n ∧ s=A 0) ∨ (Odd n ∧ s=C 0)
  west : W a=c ∧ W c=A n ∧ W (A n)=b
  south : S c=a ∧ S a=s ∧ S s=b
  westBase : Fin (n+1) → I
  southBase : Fin (n+1) → I
  hitW : Hits W westBase
  hitS : Hits S southBase

variable [AddCommGroup K]
def cur (R : Equiv.Perm I) (v : I → K) (i : I) := v i - v (R i)
def arm (R P : Equiv.Perm I) (x v : I → K) (i : I) :=
  x i - x (P i) + v i - v (R (P i))

theorem triangle {R P : Equiv.Perm I} {x v : I → K} (z : arm R P x v = 0)
    {a b c : I} (h : Triple P a b c) :
    cur R v a + cur R v b + cur R v c = 0 := by
  have f (i : I) := congrFun z i
  have d := f a; have e := f b; have g := f c
  simp only [arm, h.1,h.2.1,h.2.2, Pi.zero_apply] at d e g
  unfold cur
  calc
    _ = (x a - x b + v a - v (R b)) + (x b - x c + v b - v (R c)) +
        (x c - x a + v c - v (R a)) := by abel
    _ = 0 := by rw [d,e,g,zero_add,zero_add]

theorem segment {R P : Equiv.Perm I} {x v : I → K} (z : arm R P x v = 0)
    {a b : I} (h : Pair P a b) : cur R v a + cur R v b = 0 := by
  have d := congrFun z a; have e := congrFun z b
  rw [arm,h.1,Pi.zero_apply] at d
  rw [arm,h.2,Pi.zero_apply] at e
  unfold cur
  calc
    _ = (x a - x b + v a - v (R b)) + (x b - x a + v b - v (R a)) := by abel
    _ = 0 := by rw [d,e,zero_add]

end WireMoments
