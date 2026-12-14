import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A transversal edge is one vertex in each part. A finite cyclic group
acts on the second coordinate of each vertex by simultaneous translation.
No faithfulness or divisibility condition on the vertices is assumed upstairs. -/
namespace CyclicCovers
open Finset
variable {I V : Type*} {N : ℕ}

def Hits (H : (I → V) → Prop) (C : I → Finset V) : Prop :=
  ∀ e, H e → ∃ i, e i ∈ C i

def cost [Fintype I] (C : I → Finset V) : ℕ := ∑ i, (C i).card

def shift (a : ZMod N) (e : I → V × ZMod N) (i : I) := ((e i).1, (e i).2 + a)

def Closed (Γ : (I → V × ZMod N) → Prop) : Prop :=
  ∀ e a, Γ e → Γ (shift a e)

def Invariant (C : I → Finset (V × ZMod N)) : Prop :=
  ∀ i v t a, (v,t) ∈ C i → (v,t+a) ∈ C i

def lift (N : ℕ) (H : (I → V) → Prop) (w : I → V → ℕ)
    (e : I → V × ZMod N) : Prop :=
  H (fun i => (e i).1) ∧ ∀ a : ZMod N, ∃ i, ((e i).2+a).val < w i (e i).1

theorem closed (N : ℕ) (H : (I → V) → Prop) (w : I → V → ℕ) :
    Closed (lift N H w) := by
  rintro e a ⟨h,h'⟩
  refine ⟨h,fun b => ?_⟩
  simpa only [shift,add_assoc] using h' (a+b)

lemma intervals (N : ℕ) (f : I → ℕ) (s : Finset I) :
    ∃ b : I → ZMod N, ∀ j : ℕ, j < N → j < ∑ i ∈ s, f i →
      ∃ i ∈ s, (b i + j).val < f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun j _ h => by simp at h⟩
  | @insert x s hx ih =>
    obtain ⟨a,ha⟩ := ih
    let k := ∑ i ∈ s, f i
    refine ⟨Function.update a x (-(k : ZMod N)),?_⟩
    intro j hj h
    rw [sum_insert hx] at h
    change j < f x + k at h
    by_cases hk : j < k
    · obtain ⟨i,hi,he⟩ := ha j hj hk
      have hne : i ≠ x := fun hu => hx (hu ▸ hi)
      exact ⟨i,mem_insert_of_mem hi,by rw [Function.update_of_ne hne]; exact he⟩
    · refine ⟨x,mem_insert_self ..,?_⟩
      rw [Function.update_self,add_comm,← sub_eq_add_neg, ← Nat.cast_sub (by omega : k ≤ j),
          ZMod.val_natCast_of_lt (by omega : j-k < N)]
      omega

variable [Fintype I] [NeZero N]

theorem projects {H : (I → V) → Prop} {w : I → V → ℕ}
    (hw : ∀ e, H e → N ≤ ∑ i, w i (e i)) {e} (he : H e) :
    ∃ b : I → ZMod N, lift N H w (fun i => (e i,b i)) := by
  obtain ⟨b,hb⟩ := intervals N (fun i => w i (e i)) univ
  refine ⟨b,he,fun t => ?_⟩
  obtain ⟨i,_,hi⟩ := hb t.val (ZMod.val_lt t) (lt_of_lt_of_le (ZMod.val_lt t) (hw _ he))
  exact ⟨i,by simpa only [ZMod.natCast_zmod_val] using hi⟩

end CyclicCovers
