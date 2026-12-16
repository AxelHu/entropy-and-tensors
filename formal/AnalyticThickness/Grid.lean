import AnalyticThickness.Levels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The hypotheses on costs and jets with quadratic thresholds. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section

/-- A jet history. The index is the order minus the initial order. -/
structure History (N : ℕ) where
  a : ℝ
  b : ℝ
  H : ℝ
  Q : ℝ
  j₀ : ℕ
  u : ℕ → ℝ
  d : ℕ → ℕ → ℝ
  ha : 0 < a
  hb : 0 < b
  hH : 2*b ≤ H
  hQ : 0 ≤ Q
  hj : 0 < j₀
  ju : ∀ t < N, a ≤ u t
  jd : ∀ j t, 0 ≤ d j t
  init : d 0 0 ≤ Q
  mono : ∀ t, Antitone (fun j => d j t)
  step : ∀ j t, t < N → d j (t+1) - d j t ≤ b * (j₀+j:ℝ) - u t
  fast : ∀ (j t : ℕ), t < N → H*(j₀+j:ℝ)^2 ≤ d j t → a*(j₀+j:ℝ) ≤ u t

namespace History
variable {N : ℕ} (h : History N)

/-- Jet orders on a multiplicative grid. -/
def ord (L i : ℕ) := h.j₀ * L^i
def idx (L i : ℕ) := h.ord L i - h.j₀

theorem ge {L : ℕ} (hL : 3 ≤ L) (i : ℕ) : h.j₀ ≤ h.ord L i := by
  unfold ord
  simpa only [mul_one] using
    Nat.mul_le_mul_left h.j₀ (show 1 ≤ L^i from Nat.one_le_pow i L (by omega))

theorem idx_cast {L : ℕ} (hL : 3 ≤ L) (i : ℕ) :
    (h.j₀:ℝ) + h.idx L i = h.ord L i := by
  rw [← Nat.cast_add, idx,Nat.add_sub_of_le (h.ge hL _)]

theorem idx_mono {L : ℕ} (hL : 3 ≤ L) (i : ℕ) :
    h.idx L i ≤ h.idx L (i+1) := by
  unfold idx ord
  rw [pow_succ,← mul_assoc]
  exact Nat.sub_le_sub_right (Nat.le_mul_of_pos_right _ (by omega)) _

theorem step_up {L : ℕ} (hL : 3 ≤ L) (i : ℕ) :
    2*(h.H * (h.ord L i:ℝ)^2 + h.b * h.ord L (i+1)) ≤
      h.H * (h.ord L (i+1):ℝ)^2 := by
  have p : 0 ≤ h.H := le_trans (by linarith [h.hb]) h.hH
  have u := h.hj.trans_le (h.ge hL i)
  have v : (1:ℝ) ≤ h.ord L i := by exact_mod_cast u
  have w : (3:ℝ)*h.ord L i ≤ h.ord L (i+1) := by
    exact_mod_cast (show 3 * h.ord L i ≤ h.ord L (i+1) from by
      unfold ord
      rw [pow_succ, mul_comm 3, ←mul_assoc h.j₀ (L^i) L]
      exact Nat.mul_le_mul_left _ hL)
  have r : (0:ℝ) ≤ h.ord L (i+1) := by positivity
  have a : 2*(h.ord L i:ℝ)^2 + h.ord L (i+1) ≤ (h.ord L (i+1):ℝ)^2 := by
    nlinarith
  linarith [mul_le_mul_of_nonneg_left a p, mul_le_mul_of_nonneg_right h.hH r]

def levels (L : ℕ) (hL : 3 ≤ L) (ratio : 4*h.b ≤ h.a*L) : Levels N where
  u := h.u
  d i := h.d (h.idx L i)
  A i := h.a*h.ord L i
  B i := h.b*h.ord L i
  U i := h.H*(h.ord L i:ℝ)^2
  Q := h.Q
  C := 2*h.b*L/h.a
  base := h.hQ
  coeff := by have := h.hb; have := h.ha; positivity
  nonneg t ht := h.ha.le.trans (h.ju t ht)
  initial i := le_trans (h.mono 0 (Nat.zero_le _)) h.init
  pos i := h.jd _
  mono i t := h.mono t (h.idx_mono hL i)
  step i t ht := by
    have p := h.step (h.idx L i) t ht
    rw [h.idx_cast hL i] at p
    exact p
  speed i t ht := by
    have p := h.fast (h.idx L i) t ht
    rw [h.idx_cast hL i] at p
    exact p
  ub _ := by
    have : 0 ≤ h.H := by linarith [h.hb,h.hH]
    positivity
  bd _ := by have := h.hb; positivity
  gap := h.step_up hL
  top i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h.ha]
    unfold ord
    rw [pow_succ]
    push_cast
    exact le_of_eq (by ring)
  bottom i := by
    have eq : h.ord L (i+2) = h.ord L (i+1)*L := by
      unfold ord
      rw [pow_succ _ (i+1),mul_assoc]
    rw [eq,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg (α := ℝ) (h.ord L (i+1)))]

end History
end

end AnalyticThickness
