import DiagonalOverlap.Pair

/-! Moment expansions for realized block scores independent of the choice experiment. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω : Type*} [Fintype Ω] {m n : ℕ} [NeZero n]
  (μ : Law Ω) (Z : Candidate m n → Ω → ℝ)

def band (x : Choice m n × Ω) := ∑ i, takeAge i x.1 * Z i x.2

def bandLaw (m n : ℕ) [NeZero n] (μ : Law Ω) := indep (pickLaw m n) μ

lemma band_first :
    mean (bandLaw m n μ) (band Z) =
      (2 * (n : ℝ))⁻¹ * ∑ i, mean μ (Z i) := by
  unfold bandLaw band
  rw [mean_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mean_factor _ _ (takeAge i) (Z i), takeAge_mean]

def entry (i j : Candidate m n) :=
  mean (pickLaw m n) (fun s => takeAge i s * takeAge j s) *
    mean μ (fun w => Z i w * Z j w)

theorem band_square :
    mean (bandLaw m n μ) (fun x => (band Z x)^2) =
          ∑ i, ∑ j, entry μ Z i j := by
  have hex (x : Choice m n × Ω) :
      (band Z x)^2 =
        ∑ i, ∑ j, (takeAge i x.1 * takeAge j x.1) * (Z i x.2 * Z j x.2) := by
    unfold band
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  simp_rw [hex]
  rw [mean_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mean_sum]
  exact sum_congr rfl fun j _ =>
    mean_factor (pickLaw m n) μ (fun s => takeAge i s * takeAge j s)
      (fun w => Z i w * Z j w)

lemma square_entry_le (d : ℝ) (hz : ∀ j w, 0 ≤ Z j w) (hu : ∀ j w, Z j w ≤ d)
    (i : Candidate m n) :
    entry μ Z i i ≤ (2 * (n : ℝ))⁻¹ * (d * mean μ (Z i)) := by
  unfold entry
  rw [takeAge_diag, ← mean_left μ d (Z i)]
  exact mul_le_mul_of_nonneg_left
    (mean_mono _ (fun w => mul_le_mul_of_nonneg_right (hu i w) (hz i w))) (by positivity)

lemma off_entry_le (hz : ∀ j w, 0 ≤ Z j w) (i j : Candidate m n) (hne : i ≠ j) :
    entry μ Z i j ≤ ((n : ℝ)⁻¹)^2 * mean μ (fun w => Z i w * Z j w) :=
  mul_le_mul_of_nonneg_right (takeAge_pair i j hne)
    (mean_nn _ fun w => mul_nonneg (hz i w) (hz j w))

end DiagonalOverlap
