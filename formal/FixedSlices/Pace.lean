import FixedSlices.Abundant

/-! Slow repetition: each new scale and the sum of approximation errors are negligible. -/
noncomputable section
namespace FixedSlices
open Filter Topology Finset DiagonalDimension
open scoped Classical


lemma repeat_slow (a : ℕ → ℝ) : ∃ (p : ℕ → ℕ), Tendsto p atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, a (p n) ≤ (1 / ((p n:ℝ)+1)) * n := by
  let P (n i : ℕ) := a i ≤ (1/((i:ℝ)+1))*n
  let p n := Nat.findGreatest (P n) n
  have h (i) : ∀ᶠ n in atTop, i ≤ n ∧ P n i := by
    filter_upwards [eventually_ge_atTop i,
      small_fixed (a i) (by positivity : (0:ℝ) < 1/((i:ℝ)+1))] with n hn hm
    exact ⟨hn,hm.le⟩
  refine ⟨p,tendsto_atTop.mpr (fun i => ?_),?_⟩
  · filter_upwards [h i] with n hn
    exact Nat.le_findGreatest hn.1 hn.2
  filter_upwards [h 0] with n hn
  exact Nat.findGreatest_spec hn.1 hn.2

structure Pace where
  step : ℕ → ℝ
  loss : ℕ → ℝ
  large : ∀ n, 1 ≤ step n
  vanishes : Tendsto loss atTop (𝓝 0)
  slow : ∀ᶠ n in atTop, step n ≤ loss n*n

namespace Pace
variable (p : Pace)
def T (n : ℕ) := ∑ i ∈ range n, p.step i
def err (n : ℕ) := ∑ i ∈ range n, p.loss i * p.step i
def r (n : ℕ) := Real.exp (-p.T n)

@[simp] lemma T_zero : p.T 0 = 0 := by simp [T]
lemma T_succ (n : ℕ) : p.T (n+1) = p.T n + p.step n := sum_range_succ _ _
lemma T_ge (n : ℕ) : (n : ℝ) ≤ p.T n := by
  simpa [T] using sum_le_sum (s:=range n) (f:=fun _ => (1:ℝ)) (fun i _ => p.large i)
lemma nn (n : ℕ) : 0 ≤ p.step n := zero_le_one.trans (p.large n)
lemma inc : StrictMono p.T := strictMono_nat_of_lt_succ (fun n => by
  rw [p.T_succ]; linarith [p.large n])
lemma grows : Tendsto p.T atTop atTop := tendsto_atTop_mono p.T_ge tendsto_natCast_atTop_atTop
lemma decay : Tendsto p.r atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp p.grows)
lemma r_pos (n : ℕ) : 0 < p.r n := Real.exp_pos _
lemma r_anti : StrictAnti p.r := fun _ _ h => Real.exp_lt_exp.mpr (neg_lt_neg (p.inc h))
@[simp] lemma r_zero : p.r 0 = 1 := by simp [r]
lemma r_succ (n : ℕ) : p.r (n+1) = p.r n * Real.exp (-p.step n) := by
  rw [r,T_succ,neg_add,Real.exp_add,r]

lemma error_small {ε : ℝ} (h : 0 < ε) : ∀ᶠ n in atTop, p.err n ≤ ε*p.T n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (p.vanishes.eventually_le_const (half_pos h))
  filter_upwards [eventually_ge_atTop k,small_fixed (p.err k - ε/2*p.T k) (half_pos h)]
    with n hn hm
  have hl : p.err n - p.err k ≤ ε/2*(p.T n-p.T k) := by
    rw [err,err,T,T,←sum_range_add_sum_Ico _ hn,←sum_range_add_sum_Ico p.step hn,
      add_sub_cancel_left,add_sub_cancel_left,mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hk _ (mem_Ico.mp hi).1) (p.nn i)
  linarith only [hl,hm,mul_le_mul_of_nonneg_left (p.T_ge n) (half_pos h).le]

lemma overhead {b d : ℝ} (hb : 0 < b) (hd : b < d) (C : ℝ) :
    ∀ᶠ n in atTop, C+b*p.T (n+1) ≤ d*p.T n - p.err n := by
  let e := (d-b)/3
  have he : 0 < e := by unfold e; linarith
  filter_upwards [p.slow,p.error_small he,small_fixed C he,
    p.vanishes.eventually_le_const (div_pos he hb)] with n hs ht hc hh
  have he' := (le_div_iff₀ hb).mp hh
  rw [p.T_succ]
  unfold e at *
  linarith only [mul_le_mul_of_nonneg_left hs hb.le,ht,hc,
    mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left (p.T_ge n) he.le]

end Pace
end FixedSlices
