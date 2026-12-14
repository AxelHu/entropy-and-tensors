import CommutingGraph.Spacing

/-! A uniform approximation theorem retaining the actual denominator and equality cases. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

variable [Fintype V] {E : Finset (V × V)}
variable {K U : Subgroup H} [K.Normal] {M : ℕ}

lemma ready_bound (h : Two K) (hu : U ≤ K) (hr : ready K U M)
    (hs : Simple E) (hc : Covered E) :
    mass (core K U) ⁅U,K⁆ ∅ E ≤ density H E ∧
    density H E - mass (core K U) ⁅U,K⁆ ∅ E ≤
      ((Fintype.card V:ℝ) + E.card) * (M:ℝ)⁻¹ ∧
    (E.Nonempty → mass (core K U) ⁅U,K⁆ ∅ E = density H E → U ≤ center H) := by
  obtain ⟨h₁,h₂,h₃⟩ := approximation (core_stable h hu) hs hc hr.1 (by positivity)
  refine ⟨h₁,h₂.trans ?_,fun he ha => core_center hu (h₃ he ha).1 (h₃ he ha).2⟩
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((normed_antitone _ le_core le_core).trans hr.2) (by positivity))

def factor (b p v e : ℕ) := 2*b*(v+e)*p^e

lemma factor_pos {b p v : ℕ} (hb : 0 < b) (hp : 0 < p) (hv : 0 < v) (e : ℕ) :
    0 < factor b p v e := by unfold factor;positivity

lemma factor_eq {b p v e s : ℕ} (hb : 0 < b) (hp : 0 < p) (hv : 0 < v) (hs : 0 < s) :
    ((v:ℝ) + e) * ((factor b p v e * s^v : ℕ):ℝ)⁻¹ = radius b (s^v * p^e) := by
  unfold factor radius
  push_cast
  have hn : 0 < (v:ℝ) + e := by positivity
  field_simp

omit [K.Normal] [DecidableEq V] in
lemma base_bound {p S : ℕ} (hp : budget K ≤ p) (hu : U ≤ K) (hi : U.index ≤ S)
    (E : Finset (V × V)) :
    base U ⁅U,K⁆ E ≤ S ^ Fintype.card V * p ^ E.card := by
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hi _)
    (Nat.pow_le_pow_left ((card_le_of_le (commutator_mono hu le_rfl)).trans
      ((budget_size K).trans hp)) _)

end CommutingGraph
