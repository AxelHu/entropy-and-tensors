import DiagonalDimension.ArrayStats

/-! All regularity conditions are finite sums over independent superletters. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable (S T : Mask I n)

variable [Fintype I]

abbrev Meter (I : Type*) := Unit ⊕ Unit ⊕ I ⊕ I ⊕ I

def reading (U V : Finset I) : Meter I → A → ℝ
  | .inl _ => D.fineInfo U
  | .inr (.inl _) => D.fullInfo V
  | .inr (.inr (.inl i)) => D.travel i U
  | .inr (.inr (.inr (.inl i))) => D.travel i V
  | .inr (.inr (.inr (.inr i))) => D.travel i univ

def typical (b : ℝ) : Finset (W A n) :=
  univ.filter fun x => ∀ k, |dev D.μ (fun j => D.reading (S j) (T j) k) x| ≤ b

variable {D S T} {x : W A n} {b : ℝ} (hx : x ∈ D.typical S T b)
include hx

lemma lower_info : D.lowPrice S - b ≤ D.lowSum S x := by
  have h : |D.lowSum S x - D.lowPrice S| ≤ b := (mem_filter.mp hx).2 (.inl ())
  linarith [abs_le.mp h]

lemma upper_info : D.highSum T x ≤ D.highPrice T + b := by
  have h : |D.highSum T x - D.highPrice T| ≤ b := (mem_filter.mp hx).2 (.inr (.inl ()))
  linarith [abs_le.mp h]

lemma short_length (i : I) : D.lengthAt S x i ≤ duration S i * D.chi i + b := by
  have h := (mem_filter.mp hx).2 (.inr (.inr (.inl i)))
  simp only [dev,reading,length_mean] at h
  unfold lengthAt
  linarith [abs_le.mp h]

lemma long_length (i : I) : duration T i * D.chi i - b ≤ D.lengthAt T x i := by
  have h := (mem_filter.mp hx).2 (.inr (.inr (.inr (.inl i))))
  simp only [dev,reading,length_mean] at h
  unfold lengthAt
  linarith [abs_le.mp h]

lemma whole_length (i : I) : (n:ℝ) * D.chi i - b ≤ -Real.log |D.L x i| := by
  have h := (mem_filter.mp hx).2 (.inr (.inr (.inr (.inr i))))
  simp only [dev,reading,length_mean,length_center] at h
  rw [←D.length_all x i]
  unfold lengthAt
  linarith [abs_le.mp h]

end DIFS

end DiagonalDimension
