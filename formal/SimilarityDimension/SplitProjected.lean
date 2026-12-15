import SimilarityDimension.Delete

/-! The natural resolution is superadditive with a rotating quotient. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

variable (V : Submodule ℝ E)

lemma proj_front (w : W A m × W A n) :
    ‖shadow V (D.P w.1) - D.L w.2 • shadow V (D.P (cat w))‖ ≤ D.radius := by
  rw [← map_smul,←map_sub]
  exact (shadow_bound _ _).trans (D.front w)

lemma proj_back (w : W A m) (u v : W A n) (h : D.L u = D.L v) :
    ‖shadow V (D.P (cat (w,u))) - shadow V (D.P (cat (w,v)))‖ =
    ‖shadow (turn V (D.O w)) (D.P u) - shadow (turn V (D.O w)) (D.P v)‖ := by
  rw [←map_sub,← map_sub]
  simp only [P_cat,h,add_sub_add_left_eq_sub,←map_sub,turn_shadow,LinearIsometryEquiv.norm_map]

lemma proj_front_bound (x y : W A m × W A n) (h : D.L x.2 = D.L y.2)
    (e : D.projectQ V (cat x) = D.projectQ V (cat y)) :
    ‖shadow V (D.P x.1) - shadow V (D.P y.1)‖ ≤ ((finrank ℝ E + 2*D.radius : ℕ):ℝ) := by
  have hm : ‖D.L x.2 • shadow V (D.P (cat x)) - D.L y.2 • shadow V (D.P (cat y))‖ ≤ finrank ℝ E := by
    rw [h,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (D.Lpos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.Lone _)).trans (bucket_bound e)
  have h₁ := dist_triangle (shadow V (D.P x.1)) (D.L x.2 • shadow V (D.P (cat x))) (shadow V (D.P y.1))
  have h₂ := dist_triangle (D.L x.2 • shadow V (D.P (cat x))) (D.L y.2 • shadow V (D.P (cat y))) (shadow V (D.P y.1))
  simp only [dist_eq_norm] at h₁ h₂
  rw [norm_sub_rev (D.L y.2 • shadow V (D.P (cat y)))] at h₂
  push_cast
  linarith [D.proj_front V x,D.proj_front V y]

lemma proj_front_fee (m n : ℕ) :
    CE (indep (D.law m) (D.law n))
      (finer (fun w => (D.L w.1,D.L w.2)) (fun w => D.projectQ V (cat w))) (fun w => D.projectQ V w.1)
      ≤ cellFee E (finrank ℝ E + 2*D.radius) := by
  refine reading_fee (indep (D.law m) (D.law n))
    (finer (fun w => (D.L w.1,D.L w.2)) (fun w => D.projectQ V (cat w)))
    (fun w => shadow V (D.P w.1)) (R := finrank ℝ E + 2*D.radius) fun x y e => ?_
  exact D.proj_front_bound V y x (Prod.mk.inj (Prod.mk.inj e).1).2 (Prod.mk.inj e).2


lemma proj_back_fee (w : W A m) :
    D.proj (turn V (D.O w)) n ≤ CE (D.law n) D.L (fun y => D.projectQ V (cat (w,y))) +
      cellFee E (finrank ℝ E) := by
  refine CE_upper' _ _ _ _ ?_
  refine reading_fee _ _ (fun x => shadow (turn V (D.O w)) (D.P x)) fun x y e => ?_
  rw [←D.proj_back V w y x (Prod.mk.inj e).1]
  exact bucket_bound (Prod.mk.inj e).2

theorem proj_super (m n : ℕ) :
    D.proj V m + mean (D.law m) (fun x => D.proj (turn V (D.O x)) n) ≤
      D.proj V (m+n) + D.toll := by
  have hh := join_bound (D.law m) (D.law n) D.L D.L (D.projectQ V)
    (fun w => D.L (cat w)) (fun w => D.projectQ V (cat w))
    (fun p q hp hq => by simp only [L_cat,hp,hq]) (D.proj_front_fee V m n)
  have he := mean_mono (D.law m) (D.proj_back_fee V (n := n))
  rw [mean_add,mean_const] at he
  rw [(maps_cat D.μ m n).ce D.L (D.projectQ V)] at hh
  unfold proj toll at *
  linarith

end SIFS

end SimilarityDimension
