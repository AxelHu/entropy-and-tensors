import SecretForcing.SixCrossLift
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The six-cross inequality on the closed abelian cone

The slots can be arbitrary groups of observed coordinates, not necessarily
distinct.
-/
namespace SecretForcing.SixCross
open scoped Classical
noncomputable section
variable {α : Type*} {A : Type} [AddCommGroup A] [Finite A]

abbrev Test (α : Type*) := (Set α → ℝ) →L[ℝ] ℝ
def read (U : Set α) : Test α := ContinuousLinearMap.proj U
def given (U V : Set α) : Test α := read (U ∪ V) - read V
def fee (W U V : Set α) : Test α :=
  given W U + given W V +
    (read (U ∪ W) + read (V ∪ W) - read W - read ((U ∪ V) ∪ W))

/-- Inputs ordered as x1,...,x4,y1,...,y4,q12,q34,q13,q24,q23,c,d,a23. -/
def gap (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ q₁₂ q₃₄ q₁₃ q₂₄ q₂₃ c d a₂₃ : Set α) : Test α :=
    fee q₁₂ (x₁ ∪ y₂) (x₂ ∪ y₁) +
    fee q₃₄ (x₃ ∪ y₄) (x₄ ∪ y₃) +
    fee q₁₃ (x₁ ∪ y₃) (x₃ ∪ y₁) +
    fee q₂₄ (x₂ ∪ y₄) (x₄ ∪ y₂) +
    fee q₂₃ (x₂ ∪ y₃) (x₃ ∪ y₂) +
    fee c (q₁₂ ∪ q₃₄) (q₁₃ ∪ q₂₄) +
    fee d (c ∪ q₂₃) (x₄ ∪ y₁) +
    fee a₂₃ (x₂ ∪ y₂) (x₃ ∪ y₃) +
    given a₂₃ (x₄ ∪ y₄) + given x₁ (y₁ ∪ a₂₃) - given x₁ (d ∪ y₄)

def table (X : α → AddSubgroup A) (U : Set α) : ℝ :=
  cosetEntropy (⨅ i ∈ U, X i)

inductive Comb : (Set α → ℝ) → Prop where
  | zero : Comb 0
  | group {G : Type} [AddCommGroup G] [Finite G] (X : α → AddSubgroup G) : Comb (table X)
  | add {x y} : Comb x → Comb y → Comb (x+y)
  | smul {x} (c : ℝ) : 0 ≤ c → Comb x → Comb (c • x)

def closedAbelian (h : Set α → ℝ) : Prop := h ∈ closure {x | Comb x}

variable (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ q₁₂ q₃₄ q₁₃ q₂₄ q₂₃ c d a₂₃ : Set α)
local notation "ψ" => gap x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ q₁₂ q₃₄ q₁₃ q₂₄ q₂₃ c d a₂₃

set_option maxHeartbeats 1300000 in
theorem on_table (X : α → AddSubgroup A) : 0 ≤ ψ (table X) := by
  let t (U : Set α) : AddSubgroup A := ⨅ i ∈ U, X i
  have merge (U V : Set α) : t (U ∪ V) = t U ⊓ t V := by
    ext; simp [t]; grind
  have ch (U V : Set α) : given U V (table X) = conditional (t U) (t V) := by
    change cosetEntropy (t (U ∪ V)) - cosetEntropy (t V) = _
    rw [merge]; rfl
  have cf (W U V : Set α) : fee W U V (table X) = commonInfoError (t W) (t U) (t V) := by
    simp only [fee,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ch]
    change _ + _ + (cosetEntropy (t (U ∪ W)) + cosetEntropy (t (V ∪ W)) -
      cosetEntropy (t W) - cosetEntropy (t ((U ∪ V) ∪ W))) = _
    rw [merge,merge,merge,merge]; rfl
  simp only [gap,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ch,cf,merge]
  exact sub_nonneg.mpr (sixteen_entropy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem closed {h : Set α → ℝ} (ok : closedAbelian h) : 0 ≤ ψ h := by
  have z : {x | Comb x} ⊆ {x | 0 ≤ ψ x} := by
    intro r a
    change Comb r at a
    change 0 ≤ ψ r
    induction a with
    | zero => simp
    | group X => exact on_table _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X
    | add _ _ u v => rw [map_add]; exact add_nonneg u v
    | smul x p _ u => rw [map_smul]; exact mul_nonneg p u
  exact (closure_minimal z (isClosed_le continuous_const (ψ).continuous)) ok

/-- No enumeration of 2^16 entropy coordinates is needed for the
coarse coefficient bound in the secret-sharing application. -/
theorem stability {h k : Set α → ℝ} {ε : ℝ} (err : ∀ S, |h S - k S| ≤ ε) :
    |ψ h - ψ k| ≤ 70 * ε := by
  rw [← map_sub]
  have a (S : Set α) : |read S (h-k)| ≤ ε := err S
  have b (U V : Set α) : |given U V (h-k)| ≤ 2 * ε := by
    rw [given,ContinuousLinearMap.sub_apply,two_mul]
    exact (abs_sub _ _).trans (add_le_add (a _) (a _))
  have f (W U V : Set α) : |fee W U V (h-k)| ≤ 8 * ε := by
    simp only [fee,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (b _ _) (b _ _)))
      ((abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (a _) (a _))) (a _))) (a _)))).trans ?_)
    linarith
  simp only [gap,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]

  have combine {a b p q : ℝ} (x : |a| ≤ p) (y : |b| ≤ q) : |a+b| ≤ p+q :=
    (abs_add_le _ _).trans (add_le_add x y)
  apply (abs_sub _ _).trans
  refine (add_le_add (combine
    (combine
      (combine
        (combine (combine (combine (combine
          (combine (combine (f _ _ _) (f _ _ _)) (f _ _ _))
          (f _ _ _)) (f _ _ _)) (f _ _ _)) (f _ _ _))
        (f _ _ _))
      (b _ _))
    (b _ _)) (b _ _)).trans ?_
  linarith

theorem obstruction {h k : Set α → ℝ} {ε : ℝ} (a : closedAbelian h)
    (neg : ψ k = -1) (err : ∀ S, |h S - k S| ≤ ε) : 1 ≤ 70 * ε := by
  have b := (abs_le.mp (stability x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ q₁₂ q₃₄ q₁₃ q₂₄ q₂₃ c d a₂₃ err)).2
  linarith only [b,neg,closed x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ q₁₂ q₃₄ q₁₃ q₂₄ q₂₃ c d a₂₃ a]

end
end SecretForcing.SixCross
