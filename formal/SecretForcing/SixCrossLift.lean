import SecretForcing.SixCross
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith

/-! # Lifting the six-cross containment to a robust index inequality

First prove the approximate-expression bound on any lattice with a
monotone real valuation. Then specialize the valuation to log cardinality
on the subgroup lattice of a finite abelian group.
-/

namespace SecretForcing.SixCross

section Lattice

variable {L : Type*} [Lattice L]

structure Valuation (L : Type*) [Lattice L] where
  len : L → ℝ
  mono : Monotone len
  law : ∀ a b, len (a ⊔ b) + len (a ⊓ b) = len a + len b

namespace Valuation

variable (v : Valuation L)

def d (a b : L) : ℝ := v.len a - v.len (a ⊓ b)

def δ (a b : L) : ℝ := v.d a b + v.d b a

def err (w a b : L) : ℝ :=
  v.d a w + v.d b w + (v.len w - v.len ((a ⊓ w) ⊔ (b ⊓ w)))

theorem δ_comm (a b : L) : v.δ a b = v.δ b a := by unfold δ; exact add_comm _ _

theorem d_nonneg (a b : L) : 0 ≤ v.d a b :=
  sub_nonneg.mpr (v.mono inf_le_left)

theorem d_zero_of_le {a b : L} (h : a ≤ b) : v.d a b = 0 := by
  simp [d, inf_eq_left.mpr h]

theorem d_triangle (a b c : L) : v.d a c ≤ v.d a b + v.d b c := by
  have h₁ := v.mono (show (a ⊓ b) ⊔ (b ⊓ c) ≤ b from sup_le inf_le_right inf_le_left)
  have h₂ := v.mono (show (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c from
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  have hl := v.law (a ⊓ b) (b ⊓ c)
  unfold d
  linarith

theorem δ_triangle (a b c : L) : v.δ a c ≤ v.δ a b + v.δ b c := by
  have h₁ := v.d_triangle a b c
  have h₂ := v.d_triangle c b a
  unfold δ
  linarith

theorem d_inf (a b t : L) : v.d (a ⊓ t) (b ⊓ t) ≤ v.d a b := by
  have h := v.mono (show (a ⊓ t) ⊔ (a ⊓ b) ≤ a from sup_le inf_le_left inf_le_left)
  have hl := v.law (a ⊓ t) (a ⊓ b)
  rw [show (a ⊓ t) ⊓ (a ⊓ b) = (a ⊓ t) ⊓ (b ⊓ t) by ac_nf] at hl
  unfold d
  linarith

theorem d_alt (a b : L) : v.d a b = v.len (a ⊔ b) - v.len b := by
  unfold d
  linarith [v.law a b]

theorem d_sup (a b t : L) : v.d (a ⊔ t) (b ⊔ t) ≤ v.d a b := by
  have h := v.mono (show b ≤ (a ⊔ b) ⊓ (b ⊔ t) from le_inf le_sup_right le_sup_left)
  have hl := v.law (a ⊔ b) (b ⊔ t)
  rw [v.d_alt, v.d_alt]
  rw [show (a ⊔ b) ⊔ (b ⊔ t) = (a ⊔ t) ⊔ (b ⊔ t) by ac_nf] at hl
  linarith

theorem δ_inf (a b t : L) : v.δ (a ⊓ t) (b ⊓ t) ≤ v.δ a b := by
  exact add_le_add (v.d_inf a b t) (v.d_inf b a t)

theorem δ_sup (a b t : L) : v.δ (a ⊔ t) (b ⊔ t) ≤ v.δ a b := by
  exact add_le_add (v.d_sup a b t) (v.d_sup b a t)

theorem δ_inf_two (a b c d : L) : v.δ (a ⊓ c) (b ⊓ d) ≤ v.δ a b + v.δ c d := by
  have t := v.δ_triangle (a ⊓ c) (b ⊓ c) (b ⊓ d)
  have t₁ := v.δ_inf a b c
  have t₂ : v.δ (b ⊓ c) (b ⊓ d) ≤ v.δ c d := by simpa only [inf_comm b] using v.δ_inf c d b
  linarith

theorem δ_sup_two (a b c d : L) : v.δ (a ⊔ c) (b ⊔ d) ≤ v.δ a b + v.δ c d := by
  have t := v.δ_triangle (a ⊔ c) (b ⊔ c) (b ⊔ d)
  have t₁ := v.δ_sup a b c
  have t₂ : v.δ (b ⊔ c) (b ⊔ d) ≤ v.δ c d := by simpa only [sup_comm b] using v.δ_sup c d b
  linarith

theorem localErr (w a b : L) : v.δ w (a ⊔ b) ≤ v.err w a b := by
  have hl := v.law a b
  have ht := v.law (a ⊓ w) (b ⊓ w)
  have h₁ := v.mono (show (a ⊓ w) ⊓ (b ⊓ w) ≤ a ⊓ b from
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
  have h₂ := v.mono (show (a ⊓ w) ⊔ (b ⊓ w) ≤ w ⊓ (a ⊔ b) from
    sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (le_inf inf_le_right (inf_le_left.trans le_sup_right)))
  simp only [δ, err, d, inf_comm (a ⊔ b) w]
  linarith

theorem err_reuse (a b : L) : v.err a a b = v.d b a := by
  simp [err, d]

end Valuation

/-- At each join vertex we intentionally record an independent approximation. -/
inductive Expr (L : Type*) where
  | leaf : L → Expr L
  | meet : Expr L → Expr L → Expr L
  | join : L → Expr L → Expr L → Expr L

namespace Expr

def exactVal : Expr L → L
  | .leaf a => a
  | .meet a b => a.exactVal ⊓ b.exactVal
  | .join _ a b => a.exactVal ⊔ b.exactVal

def seenVal : Expr L → L
  | .leaf a => a
  | .meet a b => a.seenVal ⊓ b.seenVal
  | .join w _ _ => w

def error (v : Valuation L) : Expr L → ℝ
  | .leaf _ => 0
  | .meet a b => a.error v + b.error v
  | .join w a b => v.err w a.seenVal b.seenVal + (a.error v + b.error v)

theorem propagate (v : Valuation L) (e : Expr L) :
    v.δ e.seenVal e.exactVal ≤ e.error v := by
  induction e with
  | leaf a => simp [seenVal, exactVal, error, Valuation.δ, Valuation.d]
  | meet a b ha hb =>
    exact (v.δ_inf_two a.seenVal a.exactVal b.seenVal b.exactVal).trans (add_le_add ha hb)
  | join w a b ha hb =>
    apply (v.δ_triangle w (a.seenVal ⊔ b.seenVal) (a.exactVal ⊔ b.exactVal)).trans
    exact add_le_add (v.localErr w _ _)
      ((v.δ_sup_two a.seenVal a.exactVal b.seenVal b.exactVal).trans (add_le_add ha hb))

theorem liftContainment (v : Valuation L) (r l : Expr L) (h : r.exactVal ≤ l.exactVal) :
    v.d r.seenVal l.seenVal ≤ r.error v + l.error v := by
  have t₁ := v.d_triangle r.seenVal r.exactVal l.seenVal
  have t₂ := v.d_triangle r.exactVal l.exactVal l.seenVal
  have t₃ := v.d_zero_of_le h
  have e₁ := r.propagate v
  have e₂ := l.propagate v
  have z₁ := v.d_nonneg r.exactVal r.seenVal
  have z₂ := v.d_nonneg l.seenVal l.exactVal
  unfold Valuation.δ at e₁ e₂
  linarith

end Expr

end Lattice

section FiniteGroup

variable {A : Type*} [AddCommGroup A] [Finite A]

omit [Finite A] in
private theorem card_sup_mul_card_inf (a b : AddSubgroup A) :
    Nat.card ↥(a ⊔ b) * Nat.card ↥(a ⊓ b) = Nat.card a * Nat.card b := by
  have h₁ := AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup A) b (a ⊔ b) bot_le le_sup_right
  have h₂ := AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup A) (a ⊓ b) a bot_le inf_le_left
  simp only [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_sup_right,
    AddSubgroup.inf_relIndex_left] at h₁ h₂
  rw [← h₁, ← h₂]
  ac_rfl

/-- The logs may be divided by log 2 to measure information in bits. -/
noncomputable def subgroupValuation : Valuation (AddSubgroup A) where
  len a := Real.log (Nat.card a : ℝ)
  mono a b h := Real.log_le_log (by exact_mod_cast (Nat.card_pos (α := a)))
    (by exact_mod_cast (AddSubgroup.card_le_of_le h))
  law a b := by
    have p (a : AddSubgroup A) : (0 : ℝ) < Nat.card a := by exact_mod_cast Nat.card_pos (α := a)
    rw [← Real.log_mul (p (a ⊔ b)).ne' (p (a ⊓ b)).ne',
      ← Real.log_mul (p a).ne' (p b).ne', ← Nat.cast_mul, ← Nat.cast_mul,
      card_sup_mul_card_inf]

/-- Khazaei's sixteen-variable inequality (18), with each variable modeled
by the kernel of a uniform abelian coset. The terms on the right are eight
local join errors and two conditional entropies. -/
theorem sixteen (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : AddSubgroup A)
    (q₁₂ q₃₄ q₁₃ q₂₄ q₂₃ c d a₂₃ : AddSubgroup A) :
    let v : Valuation (AddSubgroup A) := subgroupValuation
    v.d (d ⊓ y₄) x₁ ≤
      v.err q₁₂ (x₁ ⊓ y₂) (x₂ ⊓ y₁) +
      v.err q₃₄ (x₃ ⊓ y₄) (x₄ ⊓ y₃) +
      v.err q₁₃ (x₁ ⊓ y₃) (x₃ ⊓ y₁) +
      v.err q₂₄ (x₂ ⊓ y₄) (x₄ ⊓ y₂) +
      v.err q₂₃ (x₂ ⊓ y₃) (x₃ ⊓ y₂) +
      v.err c (q₁₂ ⊓ q₃₄) (q₁₃ ⊓ q₂₄) +
      v.err d (c ⊓ q₂₃) (x₄ ⊓ y₁) +
      v.err a₂₃ (x₂ ⊓ y₂) (x₃ ⊓ y₃) +
      v.d (x₄ ⊓ y₄) a₂₃ + v.d (y₁ ⊓ a₂₃) x₁ := by
  let v : Valuation (AddSubgroup A) := subgroupValuation
  let crossExpr (w xi xj yi yj : AddSubgroup A) : Expr (AddSubgroup A) :=
    .join w (.meet (.leaf xi) (.leaf yj)) (.meet (.leaf xj) (.leaf yi))
  let e₁₂ := crossExpr q₁₂ x₁ x₂ y₁ y₂
  let e₃₄ := crossExpr q₃₄ x₃ x₄ y₃ y₄
  let e₁₃ := crossExpr q₁₃ x₁ x₃ y₁ y₃
  let e₂₄ := crossExpr q₂₄ x₂ x₄ y₂ y₄
  let e₂₃ := crossExpr q₂₃ x₂ x₃ y₂ y₃
  let c' : Expr (AddSubgroup A) := .join c (.meet e₁₂ e₃₄) (.meet e₁₃ e₂₄)
  let d' : Expr (AddSubgroup A) := .join d (.meet c' e₂₃) (.meet (.leaf x₄) (.leaf y₁))
  let a' : Expr (AddSubgroup A) := .join a₂₃ (.meet (.leaf x₂) (.leaf y₂)) (.meet (.leaf x₃) (.leaf y₃))
  let a'' : Expr (AddSubgroup A) := .join a₂₃ a' (.meet (.leaf x₄) (.leaf y₄))
  let r : Expr (AddSubgroup A) := .meet d' (.leaf y₄)
  let l : Expr (AddSubgroup A) := .join x₁ (.leaf x₁) (.meet (.leaf y₁) a'')
  have hc : r.exactVal ≤ l.exactVal := containment x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄
  have ht := Expr.liftContainment v r l hc
  simp only [r, l, d', c', a', a'', e₁₂, e₃₄, e₁₃, e₂₄, e₂₃, crossExpr, Expr.seenVal,
    Expr.error, add_zero, zero_add, Valuation.err_reuse] at ht
  change v.d _ _ ≤ _
  linarith

/-- Entropy in nats of a uniform coset observation with the given kernel. -/
noncomputable def cosetEntropy (x : AddSubgroup A) : ℝ :=
  Real.log (Nat.card A : ℝ) - subgroupValuation.len x

noncomputable def conditional (x y : AddSubgroup A) : ℝ :=
  cosetEntropy (x ⊓ y) - cosetEntropy y

noncomputable def conditionalMutual (x y w : AddSubgroup A) : ℝ :=
  cosetEntropy (x ⊓ w) + cosetEntropy (y ⊓ w) - cosetEntropy w -
    cosetEntropy ((x ⊓ y) ⊓ w)

noncomputable def commonInfoError (w x y : AddSubgroup A) : ℝ :=
  conditional w x + conditional w y + conditionalMutual x y w

theorem conditional_eq (x y : AddSubgroup A) :
    conditional x y = subgroupValuation.d y x := by
  simp only [conditional, cosetEntropy, Valuation.d, inf_comm]
  rw [inf_comm x y]
  ring

theorem commonInfoError_eq (w x y : AddSubgroup A) :
    commonInfoError w x y = subgroupValuation.err w x y := by
  have hl := subgroupValuation.law (x ⊓ w) (y ⊓ w)
  rw [show (x ⊓ w) ⊓ (y ⊓ w) = (x ⊓ y) ⊓ w by ac_nf] at hl
  simp only [commonInfoError, conditional_eq, conditionalMutual, cosetEntropy, Valuation.err]
  linarith

/-- Expanded entropy form of (18), proved for the coset model; probabilities
and topological closure are not needed for the finite-model inequality. -/
theorem sixteen_entropy (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : AddSubgroup A)
    (q₁₂ q₃₄ q₁₃ q₂₄ q₂₃ c d a₂₃ : AddSubgroup A) :
    conditional x₁ (d ⊓ y₄) ≤
      commonInfoError q₁₂ (x₁ ⊓ y₂) (x₂ ⊓ y₁) +
      commonInfoError q₃₄ (x₃ ⊓ y₄) (x₄ ⊓ y₃) +
      commonInfoError q₁₃ (x₁ ⊓ y₃) (x₃ ⊓ y₁) +
      commonInfoError q₂₄ (x₂ ⊓ y₄) (x₄ ⊓ y₂) +
      commonInfoError q₂₃ (x₂ ⊓ y₃) (x₃ ⊓ y₂) +
      commonInfoError c (q₁₂ ⊓ q₃₄) (q₁₃ ⊓ q₂₄) +
      commonInfoError d (c ⊓ q₂₃) (x₄ ⊓ y₁) +
      commonInfoError a₂₃ (x₂ ⊓ y₂) (x₃ ⊓ y₃) +
      conditional a₂₃ (x₄ ⊓ y₄) + conditional x₁ (y₁ ⊓ a₂₃) := by
  simpa only [conditional_eq, commonInfoError_eq] using
    sixteen x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ q₁₂ q₃₄ q₁₃ q₂₄ q₂₃ c d a₂₃

end FiniteGroup

end SecretForcing.SixCross
