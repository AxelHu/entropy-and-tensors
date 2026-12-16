import OscillatingBox.Segment
import OscillatingBox.Parameter

/-! Separation of the odd-modulus labels and one-sided error control. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma labels {r p i j i' j' : ℕ} (hp : Odd p) (hj : j < 2^r) (hj' : j' < 2^r)
    (he : 2^r * i + p*j = 2^r * i' + p*j') : i = i' ∧ j = j' := by
  have he' : p*j ≡ p*j' [MOD 2^r] := by
    rw [add_comm,add_comm (2^r * i')] at he
    have h := congrArg (· % (2^r)) he
    dsimp only at h
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at h
    exact h
  have hc := hp.coprime_two_left.pow_left r
  have hh := (he'.cancel_left_of_coprime hc).eq_of_lt_of_lt hj hj'
  subst j'
  exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel he),rfl⟩

lemma dy_error {t : ℝ} {r p j : ℕ} (h : Near t r p) (hj : j < 2^r) :
    0 ≤ (t-p*s r)*j ∧ (t-p*s r)*j ≤ s r / 2 := by
  have hn := h.large
  have he : r+(r+1) ≤ r^2 := by nlinarith
  have hj' : (j:ℝ) ≤ 2^r := by exact_mod_cast hj.le
  refine ⟨mul_nonneg (sub_nonneg.mpr h.below) (Nat.cast_nonneg _),?_⟩
  calc
    _ ≤ s (r^2) * 2^r := mul_le_mul (by linarith [h.above]) hj' (Nat.cast_nonneg _) (s_nonneg _)
    _ ≤ s (r+(r+1)) * 2^r := mul_le_mul_of_nonneg_right (s_anti he) (by positivity)
    _ = _ := by rw [s_add, s_add r 1,s_one]; linear_combination s r / 2 * s_mul r

lemma grid_id (r p i j : ℕ) :
    ((2^r * i + p*j:ℕ) : ℝ) * s r = i + (p:ℝ)*s r*j := by
  push_cast
  linear_combination (i:ℝ) * mul_s r

lemma centre_lt {t : ℝ} {r p i j i' j' : ℕ} (h : Near t r p) (hj : j < 2^r)
    (hj' : j' < 2^r) (hl : 2^r * i + p*j < 2^r * i' + p*j') :
    (i:ℝ) + t*j + s r / 2 ≤ (i':ℝ) + t*j' := by
  have ht : ((2^r * i + p*j:ℕ) : ℝ) + 1 ≤ ((2^r * i' + p*j':ℕ) : ℝ) := by
    exact_mod_cast hl
  have he := mul_le_mul_of_nonneg_right ht (s_nonneg r)
  rw [add_mul,one_mul,grid_id,grid_id] at he
  linarith [(dy_error h hj).2,(dy_error h hj').1]

lemma centre_sep {t : ℝ} {r p i j i' j' : ℕ} (h : Near t r p) (hj : j < 2^r)
    (hj' : j' < 2^r) (hn : ¬(i = i' ∧ j = j')) :
    s r/2 ≤ |((i:ℝ)+t*j)-((i':ℝ)+t*j')| := by
  rcases lt_trichotomy (2^r * i + p*j) (2^r * i' + p*j') with h'|h'|h'
  · exact le_trans (by linarith [centre_lt h hj hj' h']) (neg_le_abs _)
  · exact False.elim (hn (labels h.odd hj hj' h'))
  · exact le_trans (by linarith [centre_lt h hj' hj h']) (le_abs_self _)

end OscillatingBox
