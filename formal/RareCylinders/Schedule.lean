import RareCylinders.SquareOrder

/-! Reaching the differentiated regime, or finding a cheaper restart. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

/-- On a monotone fractional-precision path our two alternatives hold with
an explicit horizon. The visibility rule is a predicate, so a missing jet
can simply be treated as invisible, without using extended logarithms. -/
theorem order_schedule {j : ℕ} {a T : ℝ} (hj : 0 < j) (ha : 0 < a) (hT : 0 < T)
    (R : ℕ → ℝ) (vis : ℕ → ℕ → Prop) (hr : R 0 = 1) (hmono : Antitone R)
    (hspeed : ∀ h t : ℕ, 0 < h → 2*h ≤ j → ¬vis h t → a * h ≤ T * (R t - R (t+1))) :
    (∃ h t : ℕ, 0 < h ∧ 2*h ≤ j ∧ (h:ℝ)^2 ≤ (j:ℝ)^2 * R t ∧ vis h t) ∨
    ∃ t : ℕ, (t:ℝ) ≤ 1+8*T/(a*j) ∧ (j:ℝ)^2 * R t < 4 := by
  by_cases h : ∃ h t : ℕ, 0 < h ∧ 2*h ≤ j ∧ (h:ℝ)^2 ≤ (j:ℝ)^2 * R t ∧ vis h t
  · exact .inl h
  right
  let N := ⌊8*T/(a*j)⌋₊ + 1
  have hN : (N:ℝ) ≤ 1+8*T/(a*j) := by
    have hf := Nat.floor_le (show 0 ≤ 8*T/(a*j) by positivity)
    unfold N
    push_cast
    linarith
  have hN' : 8*T < N * (a*j) := by
    apply (div_lt_iff₀ (by positivity : 0 < a*j)).mp
    unfold N
    push_cast
    exact Nat.lt_floor_add_one _
  refine ⟨N,hN,?_⟩
  by_contra! hn
  have hcut : ∀ t ≤ N, 4 ≤ (j:ℝ)^2 * R t :=
    fun t ht => hn.trans (mul_le_mul_of_nonneg_left (hmono ht) (sq_nonneg _))
  have hp : ∀ t ≤ N, 0 < R t := by
    intro t ht
    by_contra! hb
    linarith [hcut t ht, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (j:ℝ)) hb]
  have chain : ∀ t ≤ N, (t:ℝ) * (a*j) ≤ 8*T*(1-Real.sqrt (R t)) := by
    intro t
    induction t with
    | zero => simp [hr]
    | succ t ih =>
      intro ht
      have ht' := Nat.le_of_succ_le ht
      obtain ⟨k, hk, hkj, hkr, hu⟩ := choose_order (hp t ht').le
        ((hmono (Nat.zero_le t)).trans_eq hr) (hcut t ht')
      have nv : ¬vis k t := fun hkt => h ⟨k,t,hk,hkj,hkr,hkt⟩
      have hi := charge_step ha hT (hp (t+1) ht).le (hp t ht')
        (hmono (Nat.le_succ t)) hu (hspeed k t hk hkj nv)
      push_cast
      linarith only [ih ht', hi]
  have he : 0 ≤ T * Real.sqrt (R N) := by positivity
  linarith only [he, chain N le_rfl, hN']

end RareCylinders
