import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contiguous blocks, with an arbitrary number of copies of every width. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

def width (e : ℕ) := (Nat.unpair (Nat.sqrt e)).1 + 1

def span (k : ℕ) := k + k*k

def start : ℕ → ℕ
  | 0 => 0
  | e+1 => start e + span (width e)

theorem pos (e : ℕ) : 0 < width e := Nat.succ_pos _

theorem repeated (k r : ℕ) (hk : 0 < k) :
    ∃ e, ∀ j < r, width (e+j) = k := by
  let m := Nat.pair (k-1) r
  refine ⟨m*m, ?_⟩
  intro j hj
  have h : r ≤ m := Nat.right_le_pair _ _
  have u : Nat.sqrt (m*m+j) = m := by
    have h1 : m ≤ Nat.sqrt (m*m+j) := Nat.le_sqrt.mpr (Nat.le_add_right _ _)
    by_contra hn
    have h2 : m+1 ≤ Nat.sqrt (m*m+j) := by omega
    have h3 := Nat.le_sqrt.mp h2
    nlinarith
  simp only [width,u,m,Nat.unpair_pair]
  omega

theorem smono : StrictMono start := by
  refine strictMono_nat_of_lt_succ (fun e => ?_)
  have := pos e
  rw [start,span]
  omega

theorem step (e : ℕ) : start (e+1) = start e + span (width e) := rfl

def core (e : ℕ) := start e + width e
def slot (e j : ℕ) := core e + j * width e
def line (e i : ℕ) := start e ≤ i ∧ i < core e
def block (e i : ℕ) := start e ≤ i ∧ i < start (e+1)
def edge (e i : ℕ) := start e < i ∧ i < start (e+1)

theorem core_lt (e : ℕ) : core e < start (e+1) := by
  have h := Nat.mul_pos (pos e) (pos e)
  rw [step,span,core]
  omega

theorem core_mem (e : ℕ) : block e (core e) :=
  ⟨Nat.le_add_right _ _, core_lt e⟩

theorem slot_mem {e j : ℕ} (hj : j < width e) : block e (slot e j) := by
  have h := Nat.mul_lt_mul_of_pos_right hj (pos e)
  unfold block slot core
  rw [step,span]
  omega

theorem slot_core (e j : ℕ) : core e ≤ slot e j := Nat.le_add_right _ _

theorem line_mem {e i : ℕ} (h : line e i) : block e i :=
  ⟨h.1,h.2.trans (core_lt e)⟩

theorem edge_mem {e i : ℕ} (h : edge e i) : block e i := ⟨h.1.le,h.2⟩

theorem unique {e f i : ℕ} (he : block e i) (hf : block f i) : e = f := by
  rcases lt_trichotomy e f with u|u|u
  · exact False.elim ((he.2.trans_le ((smono.monotone u).trans hf.1)).false)
  · exact u
  · exact False.elim ((hf.2.trans_le ((smono.monotone u).trans he.1)).false)

theorem slot_unique {e i j : ℕ} (h : slot e i = slot e j) : i = j :=
  Nat.eq_of_mul_eq_mul_right (pos e) (Nat.add_left_cancel h)

theorem prefix_clean {e j : ℕ} (h : j < width e) : line e (start e+j) :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h _⟩

end Anticipation
