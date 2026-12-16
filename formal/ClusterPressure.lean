import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! An insertion in the normalized frame, and the finite row budget in Section 5. -/
namespace ClusterPressure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Q is the old frame; V includes the connector, padding and frozen
outer frame. R is the old scale, A the outer scale, B the connector
scale. z is the new summand, p records deterministic translations
and δ is the frame discrepancy in the connector's coordinates. -/
theorem insert_step (V Q : E →ₗ[ℝ] E) (R A B : ℝ)
    (x z y y' c p e δ : E)
    (old : y = R • Q (x + c + e))
    (new : y' = (A*B*R) • V (Q (z+p)) +
      A • V (B • y + (B*R) • Q δ)) :
    y' = (A*B*R) • V (Q ((x+z)+(c+p)+(e+δ))) := by
  rw [new,old]
  simp only [map_add,map_smul]
  module

omit [NormedSpace ℝ E] in
/-- A bounded new normalized discrepancy adds to the old one;
no factor depending on previous durations is paid. -/
theorem total_error (e : ℕ → E) (h0 : e 0 = 0) (r : ℝ)
    (h : ∀ i : ℕ, ‖e (i+1)-e i‖ ≤ r) (n : ℕ) :
    ‖e n‖ ≤ (n:ℝ)*r := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hh := norm_add_le (e (n+1)-e n) (e n)
    rw [sub_add_cancel] at hh
    rw [Nat.cast_succ]
    linarith [h n]

/-- If every unfinished step gains at least a, the target must be
reached before an upper bound smaller than N*a is exceeded. -/
theorem row_budget (H : ℕ → ℝ) (N : ℕ) (a target : ℝ) (h0 : 0 ≤ H 0)
    (gain : ∀ i < N, H i < target → H i+a ≤ H (i+1))
    (cost : H N < N*a) : ∃ i < N, target ≤ H i := by
  by_contra! hn
  have low (i : ℕ) (hi : i ≤ N) : (i:ℝ)*a ≤ H i := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith [gain i hi (hn i hi),ih (Nat.le_of_succ_le hi)]
  exact cost.not_ge (low N le_rfl)

end ClusterPressure
