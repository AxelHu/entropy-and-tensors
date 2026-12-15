import SimilarityDimension.MapRate

/-! Recovery of both sides of a product at their natural resolutions; the angular part is not revealed. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

lemma front (w : W A m × W A n) :
    ‖D.P w.1 - D.L w.2 • D.P (cat w)‖ ≤ D.radius := by
  rw [P_cat,smul_add,smul_inv_smul₀ (D.Lne _), ←map_smul,←B_eq,
    sub_add_cancel_left,norm_neg,LinearIsometryEquiv.norm_map]
  exact D.Bcap _

lemma back (w : W A m) (u v : W A n) (h : D.L u = D.L v) :
    ‖D.P (cat (w,u)) - D.P (cat (w,v))‖ = ‖D.P u - D.P v‖ := by
  simp only [P_cat,h,add_sub_add_left_eq_sub,←map_sub,LinearIsometryEquiv.norm_map]

open Module
variable [FiniteDimensional ℝ E]

lemma front_bound (x y : W A m × W A n) (h : D.L x.2 = D.L y.2)
    (e : D.Q (cat x) = D.Q (cat y)) :
    ‖D.P x.1 - D.P y.1‖ ≤ ((finrank ℝ E + 2*D.radius : ℕ):ℝ) := by
  have hm : ‖D.L x.2 • D.P (cat x) - D.L y.2 • D.P (cat y)‖ ≤ finrank ℝ E := by
    rw [h,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (D.Lpos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.Lone _)).trans (bucket_bound e)
  have h₁ := dist_triangle (D.P x.1) (D.L x.2 • D.P (cat x)) (D.P y.1)
  have h₂ := dist_triangle (D.L x.2 • D.P (cat x)) (D.L y.2 • D.P (cat y)) (D.P y.1)
  simp only [dist_eq_norm] at h₁ h₂
  rw [norm_sub_rev (D.L y.2 • D.P (cat y))] at h₂
  push_cast
  linarith [D.front x,D.front y]

lemma front_fee (m n : ℕ) :
    CE (indep (D.law m) (D.law n))
      (finer (fun w => (D.L w.1,D.L w.2)) (fun w => D.Q (cat w))) (fun w => D.Q w.1)
      ≤ cellFee E (finrank ℝ E + 2*D.radius) := by
  refine reading_fee (indep (D.law m) (D.law n))
    (finer (fun w => (D.L w.1,D.L w.2)) (fun w => D.Q (cat w)))
    (fun w => D.P w.1) (R := finrank ℝ E + 2*D.radius) fun x y e => ?_
  exact D.front_bound y x (Prod.mk.inj (Prod.mk.inj e).1).2 (Prod.mk.inj e).2

lemma back_fee (w : W A m) :
    D.reading n ≤ CE (D.law n) D.L (fun y => D.Q (cat (w,y))) +
      cellFee E (finrank ℝ E) := by
  refine CE_upper' _ _ _ _ ?_
  refine reading_fee _ _ D.P fun x y e => ?_
  rw [←D.back w y x (Prod.mk.inj e).1]
  exact bucket_bound (Prod.mk.inj e).2

def toll := cellFee E (finrank ℝ E + 2*D.radius) + cellFee E (finrank ℝ E)

omit [FiniteDimensional ℝ E] in
lemma toll_nn : 0 ≤ D.toll := add_nonneg (cellFee_nn _) (cellFee_nn _)

theorem reading_super (m n : ℕ) :
    D.reading m + D.reading n ≤ D.reading (m+n) + D.toll := by
  have hh := join_bound (D.law m) (D.law n) D.L D.L D.Q
    (fun w => D.L (cat w)) (fun w => D.Q (cat w))
    (fun p q hp hq => by simp only [L_cat,hp,hq]) (D.front_fee m n)
  have he := mean_mono (D.law m) (D.back_fee (n := n))
  rw [mean_add,mean_const,mean_const] at he
  rw [(maps_cat D.μ m n).ce D.L D.Q] at hh
  unfold reading toll at *
  linarith


end SIFS

end SimilarityDimension
