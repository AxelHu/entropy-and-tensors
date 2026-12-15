import SimilarityOverlap.Deviations
import SimilarityOverlap.Information

/-! A local family of tests on the retained descendants and its single union test. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

def home (t : ℝ) (i L : ℕ) (x y : Ω) : Prop :=
  T.key (i+1) y = T.key (i+1) x ∧ ¬T.tail t i L y

def away (t : ℝ) (i L : ℕ) (x y : Ω) : Prop :=
  T.key (i+1) y ≠ T.key (i+1) x ∧ ¬T.tail t i L y

def risk (i : ℕ) (x : Ω) (R : Ω → Ω → Prop) : ℝ :=
  T.avg (i+1) x fun y => T.chance i y (R y)

lemma risk_nn (i : ℕ) (x : Ω) (R : Ω → Ω → Prop) : 0 ≤ T.risk i x R :=
  mean_nn _ fun _ => T.chance_nn _ _ _

/-- The same observation is used by every test. A false test is only
required to have small probability outside the specified close relation. -/
structure Tests (O : Ω → Z) (R : Ω → Ω → Prop) (t : ℝ) (i L : ℕ) (x : Ω) where
  test : Ω → Z → Prop
  stable : ∀ y z, T.key (i+L) y = T.key (i+L) z → test y = test z
  accept : ∀ y, T.home t i L x y → 1/2 ≤ T.chance (i+L) y (fun z => test y (O z))
  reject : ∀ y z, T.home t i L x y → T.key i z = T.key i x →
    T.away t i L x z → ¬R y z →
      T.chance (i+L) z (fun w => test y (O w)) ≤ Real.exp (-(32*t*L))

namespace Tests
variable {T : Tree Ω K} {O : Ω → Z} {R : Ω → Ω → Prop} {t : ℝ} {i L : ℕ} {x : Ω}
    (D : T.Tests O R t i L x)

def unionTest (z : Z) := ∃ y, T.home t i L x y ∧ D.test y z

lemma union_true (hl : 0 < L) (h : T.chance (i+1) x (T.tail t i L) ≤ 1/8) :
    1/3 ≤ T.chance (i+1) x (fun z => D.unionTest (O z)) := by
  have hc : 1 ≤ T.chance (i+1) x (T.tail t i L) +
      2 * T.chance (i+1) x (fun z => D.unionTest (O z)) := by
    unfold chance
    rw [←T.tower (show i+1 ≤ i+L by omega) x (fun y => bit (D.unionTest (O y)))]
    unfold avg
    rw [←mean_left,←mean_add,←mean_const (T.cond (i+1) x) 1]
    refine T.avg_le _ _ fun y hy => ?_
    by_cases ht : T.tail t i L y
    · rw [bit_yes ht]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (mean_nn _ fun _ => bit_nn _))
    have hh : T.home t i L x y := ⟨hy,ht⟩
    have hv : 1/2 ≤ T.chance (i+L) y (fun z => D.unionTest (O z)) := by
      refine (D.accept _ hh).trans (mean_mono _ fun z => ?_)
      by_cases he : D.test y (O z)
      · rw [bit_yes he,bit_yes (show D.unionTest (O z) from ⟨y,hh,he⟩)]
      rw [bit_no he];exact bit_nn _
    rw [bit_no ht]
    unfold chance avg at hv
    linarith
  linarith

lemma member_weight (hl : 0 < L) (z : Z) :
    bit (D.unionTest z) ≤ Real.exp (16*t*L) *
      T.avg i x (fun y => bit (T.home t i L x y) * bit (D.test y z)) := by
  by_cases he : D.unionTest z
  · rw [bit_yes he]
    obtain ⟨y,hy,ht⟩ := he
    have eq := T.refines i (i+1) (Nat.le_succ _) y x hy.1
    have hu : Real.exp (-(16*t*L)) ≤ T.share i (i+L) y := le_of_not_gt hy.2
    have hv : T.share i (i+L) y ≤
        T.avg i x (fun w => bit (T.home t i L x w) * bit (D.test w z)) := by
      unfold share avg
      rw [T.stable eq, ←indicator]
      refine mean_mono _ fun w => ?_
      by_cases hw : T.key (i+L) w = T.key (i+L) y
      · have hh := T.refines (i+1) (i+L) (by omega) w y hw
        have hh' : T.home t i L x w :=
          ⟨hh.trans hy.1,fun e => hy.2 ((T.tail_eq hw).mp e)⟩
        rw [if_pos hw,bit_yes hh',D.stable _ _ hw,bit_yes ht,mul_one]
      rw [if_neg hw];exact mul_nonneg (bit_nn _) (bit_nn _)
    have hh := mul_le_mul_of_nonneg_left (hu.trans hv) (Real.exp_pos (16*t*L)).le
    rwa [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  rw [bit_no he]
  exact mul_nonneg (Real.exp_pos _).le
    (mean_nn _ fun _ => mul_nonneg (bit_nn _) (bit_nn _))

end Tests

end Tree

end SimilarityOverlap
