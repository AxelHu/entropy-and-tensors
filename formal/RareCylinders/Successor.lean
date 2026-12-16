import RareCylinders.Thresholds

/-! Descent either by a restart or by differentiation at the root. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

/-- Finite recursive call. The same charge for a lower-order call can cover
the order-one test, by enlarging its second parameter. -/
inductive Call (C U : ℝ) (j : ℕ) (Q T : ℝ) : ℕ → ℝ → ℝ → Prop
  | restart (h : ℕ) (hh : 0 < h) (hj : 2*h ≤ j) :
      Call C U j Q T h (Q+U*h^2) (T*((h:ℝ)/j)^2/2)
  | derivative (inc : ℝ) (lo : 0 ≤ inc) (hi : inc ≤ U*j) :
      Call C U j Q T (j-1) (Q+inc) ((1-C/j)*T)

theorem call_invariant {C U Q T K : ℝ} {D P j : ℕ} (hj : 1 < j)
    (hc : 0 ≤ C) (hs : 2*C ≤ j) (hp : 2*C+2 ≤ (P:ℝ))
    (hd : P ≤ D) (hp' : 4 ≤ P) (hq : 0 ≤ Q) (hu : 0 ≤ U) (hk : 0 < K)
    (fit : K*(j:ℝ)^D*(Q+U*j^2) ≤ T)
    {h : ℕ} {Q' T' : ℝ} (ch : Call C U j Q T h Q' T') :
    0 < h ∧ h < j ∧ 0 ≤ Q' ∧ K*(h:ℝ)^D*(Q'+U*h^2) ≤ T' ∧
      (1+1/(j:ℝ)) * (T/(j:ℝ)^P) ≤ T'/(h:ℝ)^P := by
  have hj' : (1:ℝ) < j := by exact_mod_cast hj
  have hdh : 2*C+2 ≤ (D:ℝ) := hp.trans (by exact_mod_cast hd)
  have ht : 0 ≤ T := le_trans (by positivity) fit
  have jp : 0 < (j:ℝ) := by linarith
  cases ch with
  | restart _ hk' hkj =>
    have hp0 : (0:ℝ) < h := by exact_mod_cast hk'
    have hs' : 2*(h:ℝ) ≤ j := by exact_mod_cast hkj
    refine ⟨hk', by omega, by positivity,
      restart_threshold hp0 hs' (hp'.trans hd) hq hk.le hu fit, ?_⟩
    have he : 1+1/(j:ℝ) ≤ 2 := by
      linarith [(div_le_one jp).mpr hj'.le]
    exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ T/(j:ℝ)^P)).trans
      (lower_order_gain hp0 hs' hp' ht)
  | derivative inc ho hi =>
    refine ⟨by omega, by omega, by positivity, ?_, ?_⟩
    · rw [Nat.cast_sub hj.le,Nat.cast_one]
      exact derivative_threshold hj' hc hs hdh hq hu hk.le hi fit
    · rw [Nat.cast_sub hj.le,Nat.cast_one]
      exact derivative_gain hj' hc hs hp ht

end RareCylinders
