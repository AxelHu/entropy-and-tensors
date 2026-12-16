import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! A common termination argument for the two Kemperman transforms. -/
namespace ProductFlags
set_option maxHeartbeats 1200000

theorem transfer {H : ℕ} {P : ℕ → ℕ → Prop}
    (bounds : ∀ {a b}, P a b → a ≤ H ∧ b ≤ H)
    (step : ∀ {a b}, P a b → H < a + b →
      ∃ c d e f, P c d ∧ P e f ∧ c + e = a + a ∧ d + f = b + b ∧ a < c)
    {A B : ℕ} (hab : P A B) : A + B ≤ H := by
  suffices aux : ∀ t u a b : ℕ, P a b → 2 * H - (a + b) = t → H - a = u →
      a + b ≤ H from aux _ _ _ _ hab rfl rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u
    induction u using Nat.strong_induction_on with
    | h u inner =>
      intro a b h ht hu
      obtain ⟨ha, hb⟩ := bounds h
      by_contra! bad
      obtain ⟨c, d, e, f, hcd, hef, h₁, h₂, h₃⟩ := step h bad
      obtain ⟨hc, hd⟩ := bounds hcd
      obtain ⟨he, hf⟩ := bounds hef
      rcases lt_trichotomy (c+d) (a+b) with l|l|l
      · exact bad.not_ge (by have := ih _ (show 2*H-(e+f) < t by omega) _ _ _ hef rfl rfl; omega)
      · exact bad.not_ge (by have := inner _ (show H-c < u by omega) _ _ hcd (by omega) rfl; omega)
      · exact bad.not_ge (by have := ih _ (show 2*H-(c+d) < t by omega) _ _ _ hcd rfl rfl; omega)

end ProductFlags
