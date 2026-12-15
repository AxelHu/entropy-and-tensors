import DiagonalDimension.SmallTerms

/-! No eventual additive increment can exceed the asymptotic slope. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

open Filter Topology

theorem step_cap (n : ℕ) (α : ℝ)
    (h : ∀ᶠ t : ℕ in atTop, D.F S t + α ≤ D.F S (t+n)) :
    α ≤ D.s S*n := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 h
  have hi (m : ℕ) : D.F S (t+1) + α*m ≤ D.F S (t+1 + m*n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,←Nat.add_assoc, Nat.cast_succ, mul_add, mul_one,←add_assoc]
      exact (add_le_add_left ih α).trans (ht _ (by omega))
  by_contra! hc
  obtain ⟨m,hm⟩ := (small_fixed (D.s S*(t+1) + D.cost - D.F S (t+1))
    (sub_pos.mpr hc)).exists
  have hh := (hi m).trans (D.finite_le S (by omega))
  push_cast at hh
  linarith

theorem no_drift (k : ℕ) (β C : ℝ) (hb : 0 < β)
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      D.F S t + (D.F S n + β*n - C) ≤ D.F S (t+(n+k))) : False := by
  have hp : 0 < β/2 := by linarith
  have eh := (D.F_limit S).eventually_const_lt (show D.s S - β/2 < D.s S by linarith)
  obtain ⟨n,⟨hn,h₁⟩,⟨h₂,h₃⟩⟩ := (((eventually_gt_atTop (0:ℕ)).and eh).and
    (h.and (small_fixed (C + D.s S*k) hp))).exists
  have hh := D.step_cap S (n+k) _ h₂
  rw [Nat.cast_add] at hh
  have hl := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp h₁
  linarith

end DIFS

end DiagonalDimension
