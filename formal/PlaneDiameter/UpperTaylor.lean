import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Positivity

/-! Rounding estimates used by the upper-table calculation in
*The largest mean distance in the plane*. The only numerical constant on
the analytic side is a rational bound checked by Lean. -/

namespace PlaneDiameter.UpperTaylor

open Finset
open scoped Nat

/-- The rational π used by the manuscript's integer computation. -/
def piSeed : ℚ := 31415926535897932384626433832 / 10^28

theorem pi_seed_error : |Real.pi - (piSeed : ℝ)| ≤ 1 / (10 : ℝ)^20 := by
  rw [abs_le]
  simp only [piSeed, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  constructor
  · linarith [Real.pi_gt_d20]
  · linarith [Real.pi_lt_d20]

private theorem factorial_bound (m n : ℕ) :
    (n.factorial : ℝ) * (m.factorial : ℝ) ≤ ((m+n).factorial : ℝ) := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n m |>.trans
    (by rw [Nat.add_comm] : (n + m).factorial ∣ (m + n).factorial))

/-- Keep the initial factorial in the ordinary exponential tail bound.
This lets a degree-79 polynomial certify angles up to magnitude seven. -/
theorem exp_tail (z : ℂ) (n : ℕ) :
    ‖Complex.exp z - ∑ k ∈ range n, z^k / (k.factorial : ℂ)‖ ≤
      (‖z‖^n / (n.factorial : ℝ)) * Real.exp ‖z‖ := by
  let f : ℕ → ℂ := fun k => z^k / (k.factorial : ℂ)
  let g : ℕ → ℝ := fun k => ‖z‖^k / (k.factorial : ℝ)
  let c : ℝ := ‖z‖^n / (n.factorial : ℝ)
  have hf : HasSum f (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hg : HasSum g (Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖z‖
  have hs : Summable fun k : ℕ => ‖f (k+n)‖ := by
    exact (summable_nat_add_iff n).2 (NormedSpace.norm_expSeries_div_summable z)
  have hsum : Complex.exp z - ∑ k ∈ range n, f k = ∑' k, f (k+n) := by
    rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
  change ‖Complex.exp z - ∑ k ∈ range n, f k‖ ≤ c * Real.exp ‖z‖
  rw [hsum]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  have h := hs.tsum_le_tsum (g := fun k => c * g k) ?_ (hg.summable.mul_left c)
  · simpa only [tsum_mul_left, hg.tsum_eq] using h
  · intro k
    dsimp [f, g, c]
    simp only [pow_add, norm_div, norm_mul, Complex.norm_pow, Complex.norm_natCast]
    rw [mul_comm (‖z‖^k) (‖z‖^n), div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_bound k n)

theorem exp_tail_80 {z : ℂ} (hz : ‖z‖ ≤ 7) :
    ‖Complex.exp z - ∑ k ∈ range 80, z^k / (k.factorial : ℂ)‖ ≤
      1 / (10 : ℝ)^27 := by
  refine (exp_tail z 80).trans ?_
  have hE : Real.exp ‖z‖ ≤ (3:ℝ)^7 := by
    calc
      _ ≤ Real.exp 7 := Real.exp_le_exp.mpr hz
      _ = (Real.exp 1)^7 := by
        simpa using (Real.exp_nat_mul 1 7)
      _ ≤ _ := by gcongr; exact Real.exp_one_lt_three.le
  calc
    _ ≤ ((7:ℝ)^80 / ((80:ℕ).factorial : ℝ)) * (3:ℝ)^7 := by
      gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

/-- Direct rational-to-grid conversion. The floor is computed in ℚ. -/
def snap (S : ℕ) (x : ℚ) : ℤ := ⌊(S:ℚ)*x⌋

theorem snap_error (S : ℕ) (hS : S ≠ 0) (x : ℚ) :
    |(x : ℝ) - (snap S x : ℝ) / S| ≤ 1 / S := by
  have hpos : 0 < (S:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS
  have hl : (snap S x : ℝ) ≤ (S:ℝ)*(x:ℝ) := by
    exact_mod_cast (Int.floor_le ((S:ℚ)*x))
  have hu : (S:ℝ)*(x:ℝ) < (snap S x:ℝ)+1 := by
    exact_mod_cast (Int.lt_floor_add_one ((S:ℚ)*x))
  have hn : 0 ≤ (x:ℝ) - (snap S x:ℝ)/S := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hpos).2 (by simpa only [mul_comm] using hl)
  rw [abs_of_nonneg hn, sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
  linarith

def scale : ℕ := 10^28
def snapped (x : ℚ) : ℚ := (snap scale x : ℚ) / scale
def seriesTerm (x : ℚ) (k : ℕ) : ℚ :=
  (-1:ℚ)^(k/2) * x^k / k.factorial
def termNum (x : ℚ) (k : ℕ) : ℤ :=
  (scale:ℤ) * (-1:ℤ)^(k/2) * (snap scale x)^k

def termDen (k : ℕ) : ℕ := scale^k * k.factorial

/-- Integer numerators avoid GCD reduction of large rationals during the
kernel's finite table checks. The result is the same downward rounding. -/
def termDigit (x : ℚ) (k : ℕ) : ℤ := termNum x k / (termDen k:ℤ)

theorem termDigit_correct (x : ℚ) (k : ℕ) :
    termDigit x k = snap scale (seriesTerm (snapped x) k) := by
  unfold termDigit
  rw [← Rat.floor_intCast_div_natCast]
  change ⌊(termNum x k : ℚ)/(termDen k : ℚ)⌋ =
    ⌊(scale:ℚ)*seriesTerm (snapped x) k⌋
  congr 1
  unfold termNum termDen snapped seriesTerm
  push_cast
  rw [div_pow]
  field_simp [scale]


def cosDigit (x : ℚ) : ℤ :=
  ∑ k ∈ range 80, if k % 2 = 0 then termDigit x k else 0

def sinDigit (x : ℚ) : ℤ :=
  ∑ k ∈ range 80, if k % 2 = 0 then 0 else termDigit x k

noncomputable def ink (k : ℕ) : ℂ := if k % 2 = 0 then 1 else Complex.I

private theorem norm_ink (k : ℕ) : ‖ink k‖ = 1 := by
  unfold ink
  split <;> simp

private theorem power_I (k : ℕ) : Complex.I^k = (-1:ℂ)^(k/2) * ink k := by
  calc
    _ = (Complex.I^(2*(k/2))) * Complex.I^(k%2) := by
      rw [← pow_add]
      congr 1
      omega
    _ = _ := by
      rw [pow_mul, Complex.I_sq]
      have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hk with h|h <;> simp [ink, h]

private theorem complex_term (x : ℚ) (k : ℕ) :
    ((((x : ℝ) : ℂ) * Complex.I)^k / (k.factorial : ℂ)) =
      ((seriesTerm x k : ℝ) : ℂ) * ink k := by
  rw [mul_pow, power_I]
  push_cast [seriesTerm]
  ring

private theorem ink_sum (x : ℚ) :
    (∑ k ∈ range 80, ((((termDigit x k : ℝ) / scale : ℝ) : ℂ) * ink k)) =
      ((((cosDigit x : ℝ) / scale : ℝ) : ℂ) +
        (((sinDigit x : ℝ) / scale : ℝ) : ℂ) * Complex.I) := by
  simp only [cosDigit, sinDigit, Int.cast_sum, Complex.ofReal_sum, div_eq_mul_inv,
    sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases h : k % 2 = 0 <;> simp [ink, h]

/-- Rounding individual Taylor terms (including negative ones) costs at
most one unit per term. Both coordinates share one complex error bound. -/
theorem unit_rounded (x : ℚ) (hx : |((snapped x : ℚ) : ℝ)| ≤ 7) :
    ‖Complex.exp ((((snapped x : ℚ) : ℝ) : ℂ) * Complex.I) -
      ((((cosDigit x : ℝ) / scale : ℝ) : ℂ) +
        (((sinDigit x : ℝ) / scale : ℝ) : ℂ) * Complex.I)‖ ≤
      90 / (10:ℝ)^28 := by
  let z := (((snapped x : ℚ) : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 7 := by simpa [z, Complex.norm_mul, Real.norm_eq_abs] using hx
  rw [← ink_sum]
  let a : ℕ → ℂ := fun k => z^k / k.factorial
  let b : ℕ → ℂ := fun k => ((((termDigit x k : ℝ) / scale : ℝ) : ℂ) * ink k)
  have ha (k : ℕ) : ‖a k - b k‖ ≤ (1:ℝ) / scale := by
    change ‖z^k / k.factorial - b k‖ ≤ _
    rw [complex_term]
    dsimp only [b]
    rw [← sub_mul, Complex.norm_mul, norm_ink, mul_one, ← Complex.ofReal_sub,
       Complex.norm_real, Real.norm_eq_abs]
    rw [termDigit_correct]
    exact snap_error scale (by decide) (seriesTerm (snapped x) k)
  change ‖Complex.exp z - ∑ k ∈ range 80, b k‖ ≤ _
  calc
    _ ≤ ‖Complex.exp z - ∑ k ∈ range 80, a k‖ +
          ‖(∑ k ∈ range 80, a k) - ∑ k ∈ range 80, b k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1/(10:ℝ)^27 + ∑ _k ∈ range 80, (1:ℝ)/scale := by
      refine add_le_add (exp_tail_80 hz) ?_
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ha i))
    _ = _ := by norm_num [scale]

noncomputable def circle (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * Complex.I)

noncomputable def inkUnit (x : ℚ) : ℂ :=
  ((((cosDigit x : ℝ) / scale : ℝ) : ℂ) +
    (((sinDigit x : ℝ) / scale : ℝ) : ℂ) * Complex.I)

theorem circle_norm (a : ℝ) : ‖circle a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem circle_dist (a b : ℝ) : ‖circle a - circle b‖ ≤ |a-b| := by
  have h : circle a - circle b = circle b * (circle (a-b) - 1) := by
    unfold circle
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, Complex.norm_mul, circle_norm, one_mul]
  simpa only [circle, mul_comm Complex.I, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b))

/-- The argument tolerance is much larger than the tolerance from the
paper's rational π and leaves ample room for the final 10^-14 grid. -/
theorem unit_approx (x : ℚ) (a : ℝ) (hx : |((snapped x : ℚ) : ℝ)| ≤ 7)
    (ha : |a - (x:ℝ)| ≤ 1/(10:ℝ)^19) :
    ‖circle a - inkUnit x‖ ≤ 1/(10:ℝ)^18 := by
  have hs : |(x:ℝ) - (snapped x : ℝ)| ≤ 1/(scale:ℝ) := by
    simpa [snapped] using snap_error scale (by decide) x
  calc
    _ ≤ ‖circle a - circle (snapped x : ℝ)‖ + ‖circle (snapped x : ℝ) - inkUnit x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (|a - (x:ℝ)| + |(x:ℝ) - (snapped x:ℝ)|) + 90/(10:ℝ)^28 := by
      exact add_le_add ((circle_dist _ _).trans (abs_sub_le _ _ _)) (unit_rounded x hx)
    _ ≤ _ := by norm_num [scale] at hs ⊢; linarith

end PlaneDiameter.UpperTaylor
