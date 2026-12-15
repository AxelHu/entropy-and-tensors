import SteinerMatching.Negative
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr

/-! Finite distributions and distance energies. -/
noncomputable section
open Finset Set
namespace PlaneDiameter
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

structure Law (p : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

def avg (p : ι → ℝ) (f : ι → ℝ) := ∑ i, p i * f i
def pair (p : ι → ℝ) (D : ι → ι → ℝ) := ∑ i, ∑ j, p i * p j * D i j
def dm {G : Type*} [Dist G] (x : ι → G) := fun i j => dist (x i) (x j)
def Limit {G : Type*} [Dist G] (X : Set G) (M : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → ℝ) (_ : Law p) (x : I → G) (_ : ∀ i, x i ∈ X),
     pair p (dm x) ≤ M

variable {p : ι → ℝ}

lemma Law.mean_bound (h : Law p) {f : ι → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) : avg p f ≤ c := by
  unfold avg
  exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (h.pos i))).trans_eq
    (by rw [← sum_mul, h.sum, one_mul])

lemma Law.sum_pairs (h : Law p) : (∑ i, ∑ j, p i * p j) = 1 := by
  rw [← sum_mul_sum, h.sum, one_mul]

lemma Law.charge (h : Law p) {D D' : ι → ι → ℝ} {b : ℝ}
    (hd : ∀ i j, D i j ≤ D' i j + b) :
    pair p D ≤ pair p D' + b := by
  calc
    _ ≤ pair p (fun i j => D' i j + b) := sum_le_sum (fun i _ => sum_le_sum
      (fun j _ => mul_le_mul_of_nonneg_left (hd i j) (mul_nonneg (h.pos i) (h.pos j))))
    _ = pair p D' + b := by
      simp only [pair,mul_add,sum_add_distrib]
      rw [show (∑ i, ∑ j, p i*p j*b) = b by simp_rw [← sum_mul]; rw [h.sum_pairs,one_mul]]

lemma Law.avg_scaled (h : Law p) {f : ι → E} :
    ‖∑ i, p i • f i‖ ≤ avg p (fun i => ‖f i‖) := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  simp [norm_smul,Real.norm_of_nonneg (h.pos i)]

lemma Law.mixture (h : Law p) (x : ι → E) (y : E) :
    dist (∑ i, p i • x i) y ≤ avg p (fun i => dist (x i) y) := by
  simp only [dist_eq_norm]
  simpa only [smul_sub,sum_sub_distrib,← sum_smul,h.sum,one_smul] using
    h.avg_scaled (f:=fun i => x i - y)
