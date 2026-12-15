import SimilarityOverlap.Reserve
import SimilarityOverlap.FalseTest

/-! Predictable choices of a lookahead from each observed child. A zero length turns a test off. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {Ω K Z : Type*} [Fintype Ω]

structure Schedule (T : Tree Ω K) where
  span : ℕ → Ω → ℕ
  R : ℕ → ℕ → Ω → Ω → Prop
  step : ∀ i x y, T.key (i+1) x = T.key (i+1) y → span i x = span i y

namespace Schedule
variable {T : Tree Ω K} (D : Schedule T)

def fee (i : ℕ) (x : Ω) := bit (0 < D.span i x) * T.J i x

def frequentBill (A t : ℝ) (N i : ℕ) (x : Ω) :=
  T.J i x * T.chance (i+1) x (T.mark A t N i (D.span i x))

lemma frequent_nn (A t : ℝ) (N i : ℕ) (x : Ω) :
    0 ≤ D.frequentBill A t N i x :=
  mul_nonneg (T.J_nn _ _) (T.chance_nn _ _ _)

lemma frequent_mean (A t : ℝ) (N i : ℕ) :
    mean T.μ (D.frequentBill A t N i) =
    mean T.μ (fun x => bit (T.mark A t N i (D.span i x) x) * T.J i x) := by
  refine Eq.trans ?_ (T.tot (i+1) _)
  refine mean_eq _ fun x _ => ?_
  unfold frequentBill Tree.chance Tree.avg
  rw [mul_comm,←mean_right]
  exact T.avg_eq _ _ fun y hy => by rw [D.step i y x hy,T.J_eq hy]

lemma frequent_sum {A t : ℝ} (ha : 1 ≤ A) (ht : 0 < t) (N : ℕ) :
    (∑ i ∈ range N, mean T.μ (D.frequentBill A t N i)) ≤
      t⁻¹ * (2 * (5*t+2*A) * A * mean T.μ (T.runCost 0 N)) := by
  simp_rw [D.frequent_mean]
  rw [←mean_sum T.μ (range N) (fun x i => bit (T.mark A t N i (D.span i x) x) * T.J i x),
    le_inv_mul_iff₀ ht,←mean_left,←mean_left]
  exact mean_mono _ fun x => T.mark_pay ha ht N (fun i => D.span i x) x

def multiplier (t : ℝ) (i : ℕ) (x : Ω) :=
  D.fee i x * Real.exp (32*t*D.span i x)

def nearBill (t : ℝ) (i : ℕ) (x : Ω) :=
  D.multiplier t i x * T.risk i x (D.R i (D.span i x))

def pairBill (t : ℝ) (i : ℕ) (x : Ω) :=
  D.multiplier t i x * T.chance i x (D.R i (D.span i x) x)

lemma near_nn (t : ℝ) (i : ℕ) (x : Ω) : 0 ≤ D.nearBill t i x :=
  mul_nonneg (mul_nonneg (mul_nonneg (bit_nn _) (T.J_nn _ _))
    (Real.exp_pos _).le) (T.risk_nn _ _ _)

lemma near_mean (t : ℝ) (i : ℕ) :
    mean T.μ (D.nearBill t i) = mean T.μ (D.pairBill t i) := by
  refine Eq.trans ?_ (T.tot (i+1) _)
  refine mean_eq _ fun x _ => ?_
  unfold nearBill Tree.risk Tree.avg
  rw [←mean_left]
  exact T.avg_eq _ _ fun y hy => by simp only [pairBill,multiplier,fee,D.step i y x hy,T.J_eq hy]

end Schedule

end SimilarityOverlap
