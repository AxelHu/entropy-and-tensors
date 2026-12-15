import SimilarityOverlap.Tests

/-! Bound the union of all false tests by the actual conditional close-pair probability. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

namespace Tests
variable {T : Tree Ω K} {O : Ω → Z} {R : Ω → Ω → Prop} {t : ℝ} {i L : ℕ} {x : Ω}
    (D : T.Tests O R t i L x)

private lemma against_one (hl : 0 < L) (y : Ω) (hy : T.home t i L x y) :
    T.avg i x (fun z => bit (T.away t i L x z) * bit (D.test y (O z))) ≤
      Real.exp (-(32*t*L)) + T.chance i y (R y) := by
  have he := T.refines i (i+1) (Nat.le_succ _) y x hy.1
  unfold chance
  conv_rhs => unfold avg; rw [T.stable he,←mean_const (T.cond i x) (Real.exp _),←mean_add]
  rw [T.avg_pull (Nat.le_add_right i L) x (fun z => bit (T.away t i L x z))
    (fun z => bit (D.test y (O z))) (by
      intro v w h
      simp only [away,T.refines (i+1) (i+L) (by omega) v w h,T.tail_eq h])]
  refine T.avg_le _ _ fun z hz => ?_
  by_cases hw : T.away t i L x z
  · rw [bit_yes hw,one_mul]
    by_cases hn : R y z
    · rw [bit_yes hn]
      exact (T.chance_cap (i+L) z (fun w => D.test y (O w))).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    rw [bit_no hn, add_zero]
    exact D.reject _ _ hy hz hw hn
  rw [bit_no hw,zero_mul]
  exact add_nonneg (Real.exp_pos _).le (bit_nn _)

lemma union_outside (hl : 0 < L) :
    T.avg i x (fun z => bit (T.away t i L x z) * bit (D.unionTest (O z))) ≤
        Real.exp (16*t*L) * (Real.exp (-(32*t*L)) + T.risk i x R) := by
  let f (z y : Ω) := bit (T.home t i L x y) *
        (bit (T.away t i L x z) * bit (D.test y (O z)))
  refine le_trans (b := T.avg i x (fun z => Real.exp (16*t*L) * T.avg i x (f z)))
    (T.avg_le _ _ fun z _ => ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (D.member_weight hl (O z)) (bit_nn _)).trans_eq ?_
    unfold avg
    rw [mul_left_comm,←mean_left]
    congr 1
    exact mean_eq _ fun w _ => mul_left_comm _ _ _
  · have hq : T.avg i x (fun y =>
        bit (T.key (i+1) y = T.key (i+1) x) * T.chance i y (R y)) ≤
          T.risk i x R := by
      rw [T.share_avg (Nat.le_succ i) _ (fun y => T.chance i y (R y))]
      exact mul_le_of_le_one_left (T.risk_nn _ _ _) (T.q_cap i x)
    unfold avg at hq ⊢
    rw [mean_left,mean_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add_right hq _)) (Real.exp_pos _).le
    rw [←mean_const (T.cond i x) (Real.exp (-(32*t*L))),←mean_add]
    refine mean_mono _ fun y => ?_
    dsimp [f]
    rw [mean_left]
    by_cases hy : T.home t i L x y
    · rw [bit_yes hy,one_mul,bit_yes hy.1,one_mul]
      exact D.against_one hl y hy
    rw [bit_no hy,zero_mul]
    exact add_nonneg (Real.exp_pos _).le (mul_nonneg (bit_nn _) (T.chance_nn _ _ _))

lemma union_false (hl : 0 < L) :
    T.chance i x (fun z => D.unionTest (O z)) ≤
      T.q i x + T.chance i x (T.tail t i L) +
        Real.exp (16*t*L) * (Real.exp (-(32*t*L)) + T.risk i x R) := by
  refine le_trans ?_ (add_le_add_right (D.union_outside hl) _)
  unfold q share chance avg
  rw [←indicator,←mean_add,←mean_add]
  refine mean_mono _ fun z => ?_
  have hh := mul_nonneg (bit_nn (T.away t i L x z)) (bit_nn (D.unionTest (O z)))
  by_cases hz : T.key (i+1) z = T.key (i+1) x
  · rw [if_pos hz]
    exact (bit_cap _).trans ((le_add_of_nonneg_right (bit_nn _)).trans (le_add_of_nonneg_right hh))
  rw [if_neg hz,zero_add]
  by_cases h : T.tail t i L z
  · rw [bit_yes h]
    exact (bit_cap _).trans (le_add_of_nonneg_right hh)
  rw [bit_no h,bit_yes (show T.away t i L x z from ⟨hz,h⟩),one_mul,zero_add]

include D in
theorem detect {u : ℝ} (hu : 32 ≤ u * L) (ht : u ≤ t)
    (hl : 0 < L) (hr : u * L ≤ T.J i x)
    (htrue : T.chance (i+1) x (T.tail t i L) ≤ 1/8)
    (hfalse : T.chance i x (T.tail t i L) ≤ Real.exp (-(u*L)))
    (hnear : T.risk i x R ≤ Real.exp (-(32*t*L))) :
    u * L / 6 ≤ T.gain O i x := by
  refine T.gain_event O i x D.unionTest hu (D.union_true hl htrue)
    ((D.union_false hl).trans ?_)
  have hq : T.q i x ≤ Real.exp (-(u*L)) := by
    apply (Real.log_le_iff_le_exp (T.q_pos i x)).mp
    unfold J at hr
    linarith
  have he : Real.exp (16*t*L) * Real.exp (-(32*t*L)) ≤ Real.exp (-(u*L)) := by
    rw [←Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) L)]
  rw [mul_add]
  linarith [mul_le_mul_of_nonneg_left hnear (Real.exp_pos (16*t*L)).le]

end Tests

end Tree

end SimilarityOverlap
