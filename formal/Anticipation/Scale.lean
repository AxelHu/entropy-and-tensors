import Anticipation.Runs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Embedding the visible stream in the real line. Cylinders are balls at exact powers of sixteen. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Filter Topology
noncomputable section

def scale (n : ℕ) : ℝ := (1/16 : ℝ)^n

@[simp] theorem scale_zero : scale 0 = 1 := pow_zero _
theorem scale_pos (n : ℕ) : 0 < scale n := pow_pos (by norm_num : (0:ℝ) < 1/16) _

theorem scale_succ (n : ℕ) : scale (n+1) = scale n / 16 := by
  rw [scale,scale,pow_succ]; ring

theorem smaller {a b : ℕ} (h : a ≤ b) : scale b ≤ scale a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [scale_succ]; linarith [scale_pos b]

theorem scale_null : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)

def digit (p : Pixel) : ℝ := (if p.1 then 6 else 0) + (if p.2 then 3 else 0)

theorem digit_bound (p : Pixel) : 0 ≤ digit p ∧ digit p ≤ 9 := by
  rcases p with ⟨p,q⟩
  cases p <;> cases q <;> norm_num [digit]

theorem digit_gap {p q : Pixel} (h : p ≠ q) :
    digit p + 3 ≤ digit q ∨ digit q + 3 ≤ digit p := by
  rcases p with ⟨p,x⟩; rcases q with ⟨q,y⟩
  cases p <;> cases q <;> cases x <;> cases y <;> norm_num [digit] at *

def piece (x : Stream) (i : ℕ) := digit (pixel x i)*scale (i+1)
def tail (x : Stream) (n : ℕ) := ∑' i, piece x (i+n)
def point (x : Stream) := ∑' i, piece x i
def K : Set ℝ := Set.range point

theorem piece_small (x : Stream) (n i : ℕ) : 0 ≤ piece x (i+n) ∧
    piece x (i+n) ≤ (9 * scale (n+1)) * (1/16 : ℝ)^i := by
  constructor
  · exact mul_nonneg (digit_bound _).1 (scale_pos _).le
  · refine (mul_le_mul_of_nonneg_right (digit_bound (pixel x (i+n))).2
      (scale_pos (i+n+1)).le).trans_eq ?_
    unfold scale
    rw [show i+n+1 = n+1+i by omega,pow_add,mul_assoc]

theorem sum_small (x : Stream) (n : ℕ) : Summable (fun i => piece x (i+n)) :=
  Summable.of_nonneg_of_le (fun i => (piece_small x n i).1) (fun i => (piece_small x n i).2)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)).mul_left _)

theorem tail_small (x : Stream) (n : ℕ) : 0 ≤ tail x n ∧ tail x n ≤ scale n * (3/5) := by
  unfold tail
  refine ⟨tsum_nonneg fun i => (piece_small x n i).1,?_⟩
  refine ((sum_small x n).tsum_le_tsum (fun i => (piece_small x n i).2)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)).mul_left _)).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),scale_succ]
  ring

theorem tail_next (x : Stream) (n : ℕ) :
    tail x n = digit (pixel x n) * scale (n+1) + tail x (n+1) := by
  have h := (sum_small x n).tsum_eq_zero_add
  simpa only [Nat.zero_add,show ∀ i, i+1+n = i+(n+1) from fun i => by omega] using h

theorem same_tail {x y : Stream} {n : ℕ} (h : Same x y n) :
    point x - point y = tail x n - tail y n := by
  have hh : ∑ i ∈ range n, piece x i = ∑ i ∈ range n, piece y i := by
    apply sum_congr rfl
    intro i hi
    rw [piece,piece,h i (mem_range.mp hi)]
  have hx : Summable (piece x) := sum_small x 0
  have hy : Summable (piece y) := sum_small y 0
  unfold point tail
  rw [← hx.sum_add_tsum_nat_add n,← hy.sum_add_tsum_nat_add n,hh,add_sub_add_left_eq_sub]

theorem close {x y : Stream} {n : ℕ} (h : Same x y n) :
    dist (point x) (point y) ≤ scale n := by
  rw [Real.dist_eq,same_tail h,abs_le]
  constructor <;> linarith [(tail_small x n).1,(tail_small x n).2,
      (tail_small y n).1,(tail_small y n).2,scale_pos n]

theorem apart {x y : Stream} {n : ℕ} (h : ¬Same x y n) :
    2 * scale n < dist (point x) (point y) := by
  classical
  change ¬ ∀ j < n, pixel x j = pixel y j at h
  push Not at h
  let m := Nat.find h
  obtain ⟨hm,hd⟩ := Nat.find_spec h
  have s : Same x y m := fun i hi =>
    by_contra (fun g => Nat.find_min h hi ⟨hi.trans hm,g⟩)
  rw [Real.dist_eq,same_tail s,tail_next,tail_next y]
  have p := scale_pos (m+1)
  have a := smaller (show m+1 ≤ n from hm)
  have b := tail_small x (m+1)
  have c := tail_small y (m+1)
  change pixel x m ≠ pixel y m at hd
  rcases digit_gap hd with g|g
  · apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_right g p.le]
  · apply lt_of_lt_of_le _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right g p.le]

end

end Anticipation
