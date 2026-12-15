import SimilarityDimension.System
import DiagonalDimension.Types

/-! Scalar product cost, mean contraction exponent, and bounded clock steps. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

def step (a : A) := -Real.log (D.r a)
def ell (w : W A n) := -Real.log (D.L w)
def chi := mean D.μ D.step

include D in
lemma letters : Nonempty A := by
  by_contra! h
  have := D.μ.total
  simp at this

lemma step_pos (a : A) : 0 < D.step a :=
  neg_pos.mpr (Real.log_neg (D.rpos _) (D.rlt _))

lemma chi_pos : 0 < D.chi := by
  letI := D.letters
  exact sum_pos (s := univ) (fun a _ => mul_pos (D.pos a) (D.step_pos a)) univ_nonempty

lemma ell_eq (x : W A n) : D.ell x = ∑ j, D.step (x j) := by
  simp only [ell,L_prod,Real.log_prod (fun j _ => (D.rpos (x j)).ne'),step,sum_neg_distrib]

lemma ell_nn (x : W A n) : 0 ≤ D.ell x := by
  rw [ell_eq]; exact sum_nonneg fun _ _ => (D.step_pos _).le

lemma ell_mean (n : ℕ) : mean (D.law n) D.ell = (n:ℝ)*D.chi := by
  change mean (D.law n) (fun x => D.ell x) = _
  simp_rw [ell_eq]
  exact mean_entries D.μ D.step n

lemma ell_cat (w : W A m × W A n) : D.ell (cat w) = D.ell w.1 + D.ell w.2 := by
  rw [ell,L_cat,Real.log_mul (D.Lne _) (D.Lne _),neg_add];rfl

lemma exp_ell (w : W A n) : Real.exp (D.ell w) = (D.L w)⁻¹ := by
  rw [ell,Real.exp_neg,Real.exp_log (D.Lpos _)]

lemma exp_neg_ell (w : W A n) : Real.exp (-D.ell w) = D.L w := by
  rw [ell,neg_neg,Real.exp_log (D.Lpos _)]

lemma step_bounds : ∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ D.step x ∧ D.step x ≤ b := by
  letI := D.letters
  obtain ⟨i,_,hi⟩ := exists_min_image univ D.step univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ D.step univ_nonempty
  exact ⟨_,_,D.step_pos i,fun x => ⟨hi x (mem_univ _),hj x (mem_univ _)⟩⟩

lemma ell_bounds {a b : ℝ} (h : ∀ x, a ≤ D.step x ∧ D.step x ≤ b) (w : W A n) :
    n*a ≤ D.ell w ∧ D.ell w ≤ n*b := by
  rw [ell_eq]
  constructor
  · simpa using sum_le_sum (s := univ) (fun i _ => (h (w i)).1)
  · simpa using sum_le_sum (s := univ) (fun i _ => (h (w i)).2)

lemma L_counts (x : W A n) : D.L x = ∏ a, (D.r a) ^ (counts x a).val := by
  rw [L_prod]
  exact prod_counts x D.r

lemma L_read (x y : W A n) (h : counts x = counts y) : D.L x = D.L y := by
  rw [L_counts,L_counts,h]

lemma type_cost (n : ℕ) (q : Law (W A n)) :
    q.H D.L ≤ (Fintype.card A:ℝ) * Real.log (n+1) := by
  refine (q.H_code D.L counts D.L_read).trans_eq ?_
  simp [Real.log_pow]


end SIFS

end SimilarityDimension
