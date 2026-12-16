import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The deterministic flag step of Section 5 on an arbitrary lattice. -/
namespace SchubertFlags

variable {L : Type*} [Lattice L]

/-- Peel off the first mark, even when comparable. Its lower term
is comparable with all marks, while the upper term is above that
mark and only needs the remaining chain. -/
theorem peel (f : L → ℝ)
    (sub : ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y)
    (C : ℝ) (marks : List L) (lo : L)
    (chain : marks.Pairwise (· ≤ ·))
    (above : ∀ y ∈ marks, lo ≤ y)
    (cost : ∀ y ∈ marks, f y ≤ 0)
    (leaf : ∀ x, lo ≤ x → (∀ y ∈ marks, x ≤ y ∨ y ≤ x) → -C ≤ f x)
    (x : L) (hx : lo ≤ x) :
    -((marks.length:ℝ)+1)*C ≤ f x := by
  induction marks generalizing lo x with
  | nil => simpa using leaf x hx (by simp)
  | cons y ys ih =>
    obtain ⟨hy,hys⟩ := List.pairwise_cons.mp chain
    have e : -C ≤ f (x ⊓ y) := by
      apply leaf _ (le_inf hx (above y (by simp)))
      intro z hz
      left
      rcases List.mem_cons.mp hz with h | h
      · subst z; exact inf_le_right
      · exact le_trans inf_le_right (hy z h)
    have g : -((ys.length:ℝ)+1)*C ≤ f (x ⊔ y) := by
      apply ih y hys hy (fun z hz => cost z (by simp [hz])) _ _ le_sup_right
      intro w hw all
      apply leaf _ ((above y (by simp)).trans hw)
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · subst z; exact Or.inr hw
      · exact all z h
    rw [List.length_cons,Nat.cast_succ]
    linarith [sub x y,cost y (by simp)]

theorem flag_bound [OrderBot L] (f : L → ℝ) (C : ℝ) (marks : List L)
    (sub : ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y)
    (chain : marks.Pairwise (· ≤ ·))
    (cost : ∀ y ∈ marks, f y ≤ 0)
    (leaf : ∀ x, (∀ y ∈ marks, x ≤ y ∨ y ≤ x) → -C ≤ f x) (x : L) :
    -((marks.length:ℝ)+1)*C ≤ f x :=
  peel f sub C marks ⊥ chain (fun _ _ => bot_le) cost (fun w _ => leaf w) x bot_le

end SchubertFlags
