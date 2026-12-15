import PadicOverlap.Additive

/-! Telescoping losses for nonnested ball families, including zero-mass atoms. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

lemma shift_budget (n h : ℕ) (K : ℝ) (f : ℕ → ℝ)
    (lo : ∀ j, 0 ≤ f j) (hi : ∀ j, f j ≤ K) :
    ∑ j ∈ range n, (f (j+h)-f j) ≤ h*K := by
  have hx : (∑ j ∈ range h, f j) + ∑ j ∈ range n, f (j+h) =
      (∑ j ∈ range n, f j) + ∑ j ∈ range h, f (n+j) := by
    simpa only [Nat.add_comm h n, Nat.add_comm h _] using
      (sum_range_add f h n).symm.trans
        (by rw [Nat.add_comm h n]; exact sum_range_add f n h)
  have hh := sum_le_sum (s := range h) (fun j _ => hi (n+j))
  simp only [sum_const,card_range,nsmul_eq_mul] at hh
  rw [sum_sub_distrib]
  linarith [sum_nonneg (s := range h) (fun j _ => lo j)]

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

lemma mass_mono {A B : Finset Ω} (h : A ⊆ B) : μ.mass A ≤ μ.mass B :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => μ.nn x

lemma atom_le {x : Ω} {A : Finset Ω} (h : x ∈ A) : μ.p x ≤ μ.mass A :=
  single_le_sum (fun y _ => μ.nn y) h

lemma mass_cap (A : Finset Ω) : μ.mass A ≤ 1 :=
  (mass_mono μ (subset_univ A)).trans_eq μ.mass_univ

def logGap (S L : Finset Ω) := Real.log (μ.mass L) - Real.log (μ.mass S)

lemma gap_nn {S L : Finset Ω} (hp : 0 < μ.mass S) (h : S ⊆ L) :
    0 ≤ logGap μ S L := sub_nonneg.mpr (Real.log_le_log hp (mass_mono μ h))

theorem atom_budget (A B : ℕ → Finset Ω) (n h : ℕ) (x : Ω) (hp : 0 < μ.p x)
    (ha : ∀ j, x ∈ A j) (hab : ∀ j, A j ⊆ B j) (hba : ∀ j, B (j+h) ⊆ A j) :
    ∑ j ∈ range n, logGap μ (A j) (B j) ≤ h * -Real.log (μ.p x) := by
  let f j := -Real.log (μ.mass (B j))
  have hb j : μ.p x ≤ μ.mass (B j) := atom_le μ (hab j (ha j))
  have hlo j : 0 ≤ f j :=
    neg_nonneg.mpr (Real.log_nonpos (μ.mass_nn _) (mass_cap μ _))
  have hhi j : f j ≤ -Real.log (μ.p x) := neg_le_neg (Real.log_le_log hp (hb j))
  refine le_trans ?_ (shift_budget n h _ f hlo hhi)
  refine sum_le_sum fun j _ => ?_
  have hh := Real.log_le_log (hp.trans_le (hb _)) (mass_mono μ (hba j))
  unfold logGap f
  linarith

theorem ball_budget (A B : ℕ → Ω → Finset Ω) (n h : ℕ)
    (ha : ∀ j x, x ∈ A j x) (hab : ∀ j x, A j x ⊆ B j x)
    (hba : ∀ j x, B (j+h) x ⊆ A j x) :
    ∑ j ∈ range n, ∑ x, μ.p x * logGap μ (A j x) (B j x) ≤ h * μ.H id := by
  rw [H_id,sum_comm,← sum_neg_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  rcases (μ.nn x).eq_or_lt with hx | hx
  · simp [← hx]
  have hs := atom_budget μ (fun j => A j x) (fun j => B j x) n h x hx
    (fun j => ha j x) (fun j => hab j x) (fun j => hba j x)
  exact (mul_le_mul_of_nonneg_left hs hx.le).trans_eq (by ring)

end AffineOverlap
