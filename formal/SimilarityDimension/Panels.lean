import SimilarityDimension.Drain
import DiagonalDimension.Cons

/-! Conditioning many independent blocks separately and iterating the mean quadratic contraction. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Metric MeasureTheory Real Filter Topology
variable {b : ℕ} {f : Spin E → ℝ} {B L δ : ℝ}

variable [FiniteDimensional ℝ E]


def panels (f : Spin E → ℝ) : List (W A b) → Spin E → ℝ
  | [] => f
  | x :: w => D.glass x (panels f w)

omit [FiniteDimensional ℝ E] in
lemma panels_lip (hf : StepLip L f) (w : List (W A b)) : StepLip L (D.panels f w) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact D.glass_lip ih a

omit [FiniteDimensional ℝ E] in
lemma panels_centered {H : Subgroup (Spin E)} [CompactSpace H]
    (hf : StepLip L f) (hc : Centered D.K H f) (w : List (W A b)) :
    Centered D.K H (D.panels f w) := by
  induction w with
  | nil => exact hc
  | cons a w ih => exact D.glass_centered (D.panels_lip hf w).cont ih a

def tint (f : Spin E → ℝ) (b n : ℕ) :=
  mean (words (D.law b) n) fun z => energy (D.panels f (List.ofFn z))

lemma tint_succ (f : Spin E → ℝ) (b n : ℕ) :
    D.tint f b (n+1) = mean (words (D.law b) n) (fun w =>
      mean (D.law b) fun x => energy (D.glass x (D.panels f (List.ofFn w)))) := by
  rw [tint,mean_cons,mean_mul]
  simp [List.ofFn_succ,prepend,panels]

theorem tint_iterate {H : Subgroup (Spin E)} [CompactSpace H]
    (hf : StepLip L f) (hc : Centered D.K H f) (hn : Net H (D.moves b) B δ)
    (hb : 0 ≤ B) (hd : 0 ≤ δ) (hL : 0 ≤ L) {c : ℝ}
    (hc' : 0 < c) (h1 : c ≤ 1) (hs : c * (D.penalty b * B^2) ≤ 1) (n : ℕ) :
    D.tint f b n ≤ (1-c)^n * energy f + 2*(L*δ)^2 := by
  let Z := 2*(L*δ)^2
  induction n with
  | zero =>
    simp only [tint,List.ofFn_zero,panels,mean_const,pow_zero,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    have h (w : W (W A b) n) :
        mean (D.law b) (fun x => energy (D.glass x (D.panels f (List.ofFn w)))) ≤
          (1-c)*energy (D.panels f (List.ofFn w))+c*Z := by
      have hl := D.panels_lip hf (List.ofFn w)
      have he := D.drain_energy (D.panels_centered hf hc (List.ofFn w)) hn hb hd hl hL
      have hq := mul_le_mul_of_nonneg_right hs (D.drain_nn hl.cont b)
      unfold Z
      unfold drain at he hq
      linarith only [hq,mul_le_mul_of_nonneg_left he hc'.le]
    rw [tint_succ]
    refine (mean_mono _ h).trans ?_
    rw [mean_add,mean_left,mean_const,pow_succ']
    unfold tint at ih
    unfold Z
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h1)]

end SIFS

end SimilarityDimension
