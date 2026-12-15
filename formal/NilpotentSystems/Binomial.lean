import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-! Nonnegative integer-valued coordinates of bounded weighted degree. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup
open scoped BigOperators Classical commutatorElement

abbrev Input (J : Type) := J → ℕ

variable {J L : Type}

inductive Token (w : J → ℕ) : ℕ → (Input J → ℕ) → Prop
  | const (c : ℕ) : Token w 0 (fun _ => c)
  | binom (i : J) (k : ℕ) : Token w (k*w i) (fun z => (z i).choose k)
  | add {n : ℕ} {p q} : Token w n p → Token w n q → Token w n (fun z => p z + q z)
  | mul {n m : ℕ} {p q} : Token w n p → Token w m q → Token w (n+m) (fun z => p z * q z)
  | raise {n m : ℕ} {p} : Token w n p → n ≤ m → Token w m p

namespace Token

variable {w : J → ℕ} {v : L → ℕ} {n : ℕ} {p : Input J → ℕ}

lemma constant (n k : ℕ) : Token w n (fun _ => k) := (const k).raise (Nat.zero_le _)

lemma coord (w : J → ℕ) (i : J) : Token w (w i) (fun z => z i) := by
  simpa using binom (w:=w) i 1

lemma rename (hp : Token w n p) (e : J → L) (h : ∀ i, v (e i) = w i) :
    Token v n (fun z => p (z ∘ e)) := by
  induction hp with
  | const c => exact const c
  | binom i k => rw [← h]; exact binom (e i) k
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | raise _ hnm ha => exact ha.raise hnm

lemma sum {ι : Type} (S : Finset ι) {q : ι → Input J → ℕ}
    (h : ∀ j ∈ S, Token w n (q j)) : Token w n (fun x => ∑ j ∈ S, q j x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (constant (w:=w) n 0)
  | @insert i S hs ih =>
    simp_rw [Finset.sum_insert hs]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Token

def unit (j : J) : Input J := Pi.single j 1

lemma unit_at (i j : J) : unit i j = if j = i then 1 else 0 := by
  simp [unit,Pi.single_apply]

end NilpotentSystems
