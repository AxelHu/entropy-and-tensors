import MixedSubstitution.Heights

/-! Sum local length drops by a sliding telescoping sum. -/
namespace MixedSubstitution
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


def history (f : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | d+1 => history f n d + (f 0 - f (n-d))

lemma history_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n d : ℕ) :
    history f n d ≤ d * f 0 := by
  induction d with
  | zero => simp [history]
  | succ d ih =>
    rw [history];push_cast
    linarith [hf (n-d)]

lemma history_step (f : ℕ → ℝ) (n d : ℕ) :
    history f (n+1) (d+1) = history f n (d+1) + (f (n-d) - f (n+1)) := by
  induction d with
  | zero => simp [history]
  | succ d ih =>
    conv_lhs => rw [history]
    conv_rhs => lhs; rw [history]
    rw [ih,Nat.succ_sub_succ_eq_sub]
    ring

lemma history_pos {f : ℕ → ℝ} (hf : Antitone f) (n d : ℕ) :
    0 ≤ history f n d := by
  induction d with
  | zero => simp [history]
  | succ d ih =>
    rw [history]
    exact add_nonneg ih (sub_nonneg.mpr (hf (Nat.zero_le _)))

end
end MixedSubstitution
