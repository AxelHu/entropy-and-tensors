import DiagonalDimension.Typical

/-! Count the exact label keys of the typical words by their product probabilities. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

lemma varying_prob {X : Type*} (μ : Law A) (f : Fin n → A → X) (x : W A n) :
    prob (words μ n) (fun z i => f i (z i)) (fun i => f i (x i)) =
    ∏ i, prob μ (f i) (f i (x i)) := by
  unfold prob mass
  simp only [sum_filter,words,iid,joint,funext_iff]
  rw [Fintype.prod_sum (fun i y => if f i y = f i (x i) then μ.p y else 0)]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_ite_zero]
  simp only [mem_univ,forall_true_left]

lemma key_count {X : Type*} [DecidableEq X] (μ : Law A) (f : A → X) (U : Finset A) (c : ℝ)
    (h : ∀ x ∈ U, Real.exp (-c) ≤ prob μ f (f x)) :
    ((U.image f).card:ℝ) ≤ Real.exp c := by
  have hh : ∑ y ∈ U.image f, prob μ f y ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (image_mono f (subset_univ U))
      (fun _ _ _ => prob_ge μ f _)).trans_eq (by
        convert prob_sum μ f using 1
        congr 2
        exact Subsingleton.elim _ _)
  rw [←div_le_one (Real.exp_pos _),div_eq_mul_inv,←Real.exp_neg,←nsmul_eq_mul,←sum_const]
  refine le_trans (sum_le_sum ?_) hh
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact h x hx

namespace DIFS
variable (D : DIFS A I)

def codes (T : Mask I n) (x : W A n) (j : Fin n) := D.atom (T j) (x j)

lemma codes_prob (T : Mask I n) (x : W A n) :
    prob (D.law n) (D.codes T) (D.codes T x) = Real.exp (-D.highSum T x) := by
  unfold highSum fullInfo info
  rw [←sum_neg_distrib,Real.exp_sum]
  simp only [neg_neg,Real.exp_log (prob_pos D.μ _ (D.pos _))]
  exact varying_prob D.μ (fun j => D.atom (T j)) x

lemma codes_count [Fintype I] (S T : Mask I n) (b : ℝ) :
    (((D.typical S T b).image (D.codes T)).card:ℝ) ≤ Real.exp (D.highPrice T+b) := by
  refine key_count (D.law n) (D.codes T) (D.typical S T b) (D.highPrice T+b) fun x hx => ?_
  rw [codes_prob]
  exact Real.exp_le_exp.mpr (neg_le_neg (upper_info hx))

end DIFS

end DiagonalDimension
