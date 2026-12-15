import DiagonalDimension.Bank
import DiagonalDimension.SmallTerms

/-! A linear amount of variance, uniformly in every possible intervening product path. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

variable (S : Finset I)

def surplus := D.R S - D.s S - D.colorCost

theorem credit {M H : ℕ} (p : ScalePath I M) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (m a : ℕ) (he : (p.ladder (D.P S (n:=n)) ε).Ends (D.P S) H) :
    (m:ℝ)*D.surplus S*n ≤
      m*(D.cost + meshFee I ε) + (Fintype.card A:ℝ)*Real.log (m+1)*n +
      unitCost m M * allowance A I * AffineOverlap.budget a * n +
      unitCost m M * 2^a * D.stake S ε p n H := by
  have h := mean_mono (D.law n) (D.fiber_bill S p ε m a H he)
  simp only [mean_add,mean_const,mean_left,←D.stake_eq S ε p n H] at h
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have hl := mul_le_mul_of_nonneg_left ((D.exact_floor S hn).trans (D.exact_after_colors S n)) hm
  have hu := mul_le_mul_of_nonneg_left ((D.coarse_after_colors S n hε).trans
    (add_le_add_left (D.finite_le S hn) (meshFee I ε))) hm
  unfold surplus
  linarith only [h,hl,hu]

open Filter Topology

theorem stake_lower (M : ℕ) (hs : 0 < D.surplus S) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ᶠ H : ℕ in atTop, ∀ p : ScalePath I M, c*n ≤ D.stake S ε p n H := by
  have hq : 0 < D.surplus S / 4 := by linarith
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (log_small (Fintype.card A) hq)).exists
  let G := (m:ℝ) * D.surplus S / 4
  have hg : 0 < G := by unfold G;positivity
  have hh := budget_zero.const_mul (unitCost m M * allowance A I)
  rw [mul_zero] at hh
  obtain ⟨a,ha⟩ := (hh.eventually_lt_const hg).exists
  let C := unitCost m M * 2^a
  have hc : 0 ≤ C := mul_nonneg (unitCost_nn _ _) (by positivity)
  refine ⟨G / (C+1),by positivity,fun ε hε => ?_⟩
  filter_upwards [small_fixed ((m:ℝ)*(D.cost+meshFee I ε)) hg,
    eventually_gt_atTop (0:ℕ)] with n hfit hn
  filter_upwards [horizon (M:=M) (D.P S (n:=n)) hε] with H he
  intro p
  have h := D.credit S p hn hε m a (he p)
  have hz : 0 ≤ D.stake S ε p n H :=
    sum_nonneg fun j _ => D.potential_nn S ε (p.r j) n
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hm'.le (Nat.cast_nonneg (α:=ℝ) n)
  have h2 := mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg (α:=ℝ) n)
  unfold C G at *
  linarith only [h,h1,h2,hfit,hz]

end DIFS

end DiagonalDimension
