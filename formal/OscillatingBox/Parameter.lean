import OscillatingBox.Power

/-! Nested dyadic intervals with odd numerators and very long gaps. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def exponent : ℕ → ℕ
  | 0 => 4
  | j+1 => exponent j ^ 3

def digit : ℕ → ℕ
  | 0 => 1
  | j+1 => digit j * 2^(exponent (j+1) - exponent j) + 1

lemma exp_ge (j : ℕ) : j + 4 ≤ exponent j := by
  induction j with
  | zero => simp [exponent]
  | succ j ih =>
    rw [exponent, pow_succ]
    have h := Nat.le_self_pow (n := 2) (by decide) (exponent j)
    nlinarith

lemma gap (j : ℕ) : exponent j ^ 2 + 1 ≤ exponent (j+1) := by
  rw [exponent,pow_succ]
  have h := exp_ge j
  have hp : 0 < exponent j ^ 2 := pow_pos (by omega) _
  nlinarith

lemma exp_lt (j : ℕ) : exponent j < exponent (j+1) := by
  have h := gap j
  have := Nat.le_self_pow (n := 2) (by decide) (exponent j)
  omega

lemma digit_odd (j : ℕ) : Odd (digit j) := by
  cases j with
  | zero => exact ⟨0,rfl⟩
  | succ j =>
    rw [digit]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show exponent (j+1) - exponent j ≠ 0 from Nat.sub_ne_zero_of_lt (exp_lt j))
    rw [hk,pow_succ]
    exact ⟨digit j * 2^k, by ring⟩

def approx (j : ℕ) : ℝ := (digit j : ℝ) * s (exponent j)
def upper (j : ℕ) : ℝ := approx j + s (exponent j ^ 2)

lemma approx_next (j : ℕ) : approx (j+1) = approx j + s (exponent (j+1)) := by
  have he : s (exponent (j+1)) =
      s (exponent (j+1) - exponent j) * s (exponent j) := by
    rw [← s_add, Nat.sub_add_cancel (exp_lt j).le]
  unfold approx
  rw [digit,he]
  push_cast
  rw [add_mul,one_mul, mul_assoc,← mul_assoc ((2:ℝ)^_), mul_s,one_mul]

lemma approx_mono : Monotone approx :=
  monotone_nat_of_le_succ fun j => by rw [approx_next]; exact le_add_of_nonneg_right (s_nonneg _)

lemma upper_anti : Antitone upper := by
  refine antitone_nat_of_succ_le fun j => ?_
  have h := s_anti (gap j)
  rw [s_add,s_one] at h
  have g := s_anti (Nat.le_self_pow (n := 2) (by decide) (exponent (j+1)))
  unfold upper
  rw [approx_next]
  linarith

lemma approx_upper (i j : ℕ) : approx i ≤ upper j := by
  have h (l : ℕ) : approx l ≤ upper l := le_add_of_nonneg_right (s_nonneg _)
  rcases le_total i j with h'|h'
  · exact (approx_mono h').trans (h j)
  · exact (h i).trans (upper_anti h')

def θ : ℝ := sSup (Set.range approx)

lemma approx_le (j : ℕ) : approx j ≤ θ := by
  have h : BddAbove (Set.range approx) :=
    ⟨upper 0,fun _ ⟨i,hi⟩ => hi ▸ approx_upper i 0⟩
  exact le_csSup h (Set.mem_range_self j)

lemma theta_le (j : ℕ) : θ ≤ upper j :=
  csSup_le (Set.range_nonempty _) (fun _ ⟨i,hi⟩ => hi ▸ approx_upper i j)

lemma theta_bounds : 0 ≤ θ ∧ θ ≤ 1 := by
  constructor
  · exact (mul_nonneg (Nat.cast_nonneg _) (s_nonneg _)).trans (approx_le 0)
  · exact (theta_le 0).trans (by norm_num [upper,approx,digit,exponent,s])

structure Near (t : ℝ) (r p : ℕ) : Prop where
  large : 4 ≤ r
  odd : Odd p
  bounded : p ≤ 2^r
  below : p * s r ≤ t
  above : t ≤ p * s r + s (r^2)

lemma approximants (j : ℕ) : Near θ (exponent j) (digit j) := by
  refine ⟨by have := exp_ge j; omega, digit_odd j, ?_, approx_le j, theta_le j⟩
  have h : (digit j:ℝ) * s (exponent j) ≤ 1 := (approx_le j).trans theta_bounds.2
  rw [← nat_mul_s (exponent j)] at h
  exact_mod_cast (le_of_mul_le_mul_right h (s_pos _))

end OscillatingBox
