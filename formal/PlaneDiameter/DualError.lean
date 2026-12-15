import PlaneDiameter.Price

/-! Error control for an approximate distance matrix, including signed prices. -/
noncomputable section
open Finset Set
namespace PlaneDiameter
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def row (q : κ → ℝ) (D : κ → κ → ℝ) (i : κ) := ∑ j, q j * D i j

lemma row_error {D H : κ → κ → ℝ} {e : ℝ} {q : κ → ℝ}
    (he : ∀ i j, |D i j-H i j| ≤ e) (i : κ) :
    |row q D i-row q H i| ≤ e * ∑ j, |q j| := by
  rw [row,row,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [← mul_sub, abs_mul, mul_comm e]
  exact mul_le_mul_of_nonneg_left (he i j) (abs_nonneg _)

lemma as_rows {D : κ → κ → ℝ} {q : κ → ℝ} :
    pair q D = avg q (row q D) := by
  simp only [pair,avg,row,mul_sum,← mul_assoc]

lemma pair_error {D H : κ → κ → ℝ} {e : ℝ} {q : κ → ℝ}
    (he : ∀ i j, |D i j-H i j| ≤ e) :
    |pair q D-pair q H| ≤ e * (∑ i, |q i|)^2 := by
  rw [as_rows,as_rows,avg,avg,← sum_sub_distrib,sq,← mul_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,mul_comm _ |q i|]
  exact mul_le_mul_of_nonneg_left (row_error he i) (abs_nonneg _)

lemma price_error {D H : κ → κ → ℝ} {e M : ℝ} {q : κ → ℝ}
    (h : 0 ≤ e) (he : ∀ i j, |D i j-H i j| ≤ e)
    (hb : ∑ i, |q i| ≤ 2) (test : ∀ i, 2*row q H i-pair q H+8*e ≤ M) (i : κ) :
    2*row q D i-pair q D ≤ M := by
  have h0 := sum_nonneg (s:=univ) (fun j _ => abs_nonneg (q j))
  have h1 := mul_le_mul_of_nonneg_left hb h
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hb 2) h
  linarith [test i,(abs_le.mp (row_error (q:=q) he i)).2,
    (abs_le.mp (pair_error (q:=q) he)).1]

lemma test_lower {D H : κ → κ → ℝ} {e M : ℝ} {q : κ → ℝ}
    (h : 0 ≤ e) (he : ∀ i j, |D i j-H i j| ≤ e) (hp : Law q)
    (test : M ≤ pair q H-8*e) : M ≤ pair q D := by
  have h' := (abs_le.mp (pair_error (q:=q) he)).1
  have ht : (∑ i, |q i|) = 1 := by simp_rw [abs_of_nonneg (hp.pos _)]; exact hp.sum
  rw [ht] at h'
  linarith
