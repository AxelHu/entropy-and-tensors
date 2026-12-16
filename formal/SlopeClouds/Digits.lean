import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

/-- Length of a middle-half interval at depth n. -/
def q (n : ℕ) := (4:ℝ)⁻¹ ^ n

@[simp] lemma q_zero : q 0 = 1 := by simp [q]
lemma q_pos (n : ℕ) : 0 < q n := by unfold q; positivity
lemma q_le_one (n : ℕ) : q n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma q_add (a b : ℕ) : q (a+b) = q a * q b := pow_add _ _ _
lemma q_succ (n : ℕ) : q (n+1) = q n / 4 := by rw [q_add]; norm_num [q]; ring
lemma q_anti : Antitone q := fun _ _ h =>
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma q_bound {n : ℕ} (hn : 0 < n) : q n ≤ 1/4 :=
  (q_anti hn).trans (by norm_num [q])
lemma q_mul (n : ℕ) : q n * 4^n = 1 := by
  unfold q
  rw [← mul_pow]
  norm_num
lemma q_small {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, q n < ε :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4⁻¹)
    (by norm_num)).eventually (gt_mem_nhds hε)).exists

/-- Left endpoints in increasing order, zero-based. -/
def bead : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, i => bead n (i/2) + 3 * (i%2:ℕ) * q (n+1)

@[simp] lemma bead_zero (n : ℕ) : bead n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bead,ih]

lemma bead_mem (n i : ℕ) : 0 ≤ bead n i ∧ bead n i + q n ≤ 1 := by
  induction n generalizing i with
  | zero => simp [bead]
  | succ n ih =>
    rw [bead,q_succ]
    have h := ih (i/2)
    have hi : ((i%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show i%2 ≤ 1 by omega)
    have hm := mul_le_mul_of_nonneg_right hi (q_pos n).le
    exact ⟨add_nonneg h.1 (by have := q_pos n; positivity),by linarith [h.2]⟩

lemma bead_order (n : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < 2^n) :
    3*((j:ℝ)-i)*q n ≤ bead n j - bead n i := by
  induction n generalizing i j with
  | zero =>
    norm_num at hj
    have he : i = j := by omega
    simp [he]
  | succ n ih =>
    rw [pow_succ] at hj
    have h₁ : i/2 ≤ j/2 := by omega
    have h₂ := ih h₁ (by omega)
    have h₃ := mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr h₁)) (q_pos n).le
    have e (w : ℕ) : (w:ℝ) = 2*((w/2:ℕ):ℝ)+((w%2:ℕ):ℝ) := by
      exact_mod_cast (show w = 2*(w/2)+w%2 by omega)
    rw [bead,bead,q_succ]
    linarith [congrArg (fun x => x * q n) (e i),congrArg (fun x => x * q n) (e j)]

lemma bead_add (n m i j : ℕ) (hj : j < 2^m) :
    bead (n+m) (i*2^m+j) = bead n i + q n * bead m j := by
  induction m generalizing j with
  | zero =>
    norm_num at hj
    subst j
    simp
  | succ m ih =>
    rw [pow_succ] at hj
    rw [pow_succ,← mul_assoc,Nat.add_succ,bead,
      show (i*2^m*2+j)/2 = i*2^m+j/2 by omega,
      show (i*2^m*2+j)%2 = j%2 by omega,ih _ (by omega),bead,
      Nat.add_assoc,q_add n (m+1)]
    ring

lemma bead_sep {n i j : ℕ} (hi : i < 2^n) (hj : j < 2^n) (hne : i ≠ j) :
    3*q n ≤ |bead n i - bead n j| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have ht : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [bead_order n h.le hj, mul_le_mul_of_nonneg_right ht (q_pos n).le,
      neg_le_abs (bead n i - bead n j)]
  · have ht : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [bead_order n h.le hi, mul_le_mul_of_nonneg_right ht (q_pos n).le,
      le_abs_self (bead n i - bead n j)]

end SlopeClouds
