import Anticipation.Fork

/-! A single positive lower exponent, or any finite full-support upper exponent, forces a thin level. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Metric MeasureTheory
variable {μ : Measure ℝ} [IsFiniteMeasure μ]


omit [IsFiniteMeasure μ] in
theorem narrow_of_slow {s C : ℝ} (p : 0 < s) (g : Slow μ s C) :
    ∃ k, 2 ≤ k ∧ Narrow μ k := by
  have h : 1 < (16:ℝ)^s := Real.one_lt_rpow (by norm_num) p
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (8*C) h
  let k := n+2
  have u := hn.trans_le (pow_le_pow_right₀ h.le (show n ≤ k from Nat.le_add_right n 2))
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm s,Real.rpow_natCast_mul (by norm_num)] at u
  refine ⟨k,by omega,?_⟩
  intro x a
  have v := (mul_le_mul_of_nonneg_right u.le (mass_nonneg μ x (a+k))).trans (g x a k)
  by_cases hC : 0 < C
  · rw [mul_comm (8:ℝ),mul_assoc] at v
    exact le_of_mul_le_mul_left v hC
  · have q := (g x a k).trans (mul_nonpos_of_nonpos_of_nonneg
      (not_lt.mp hC) (mass_nonneg μ x a))
    have r : mass μ x (a+k) ≤ 0 := nonpos_of_mul_nonpos_right q (by positivity)
    linarith [mass_nonneg μ x a]

theorem other_child (x : Stream) (a : ℕ) :
    ∃ y, Same y x a ∧ ¬Same y x (a+16) := by
  obtain ⟨S,hc,hs,hd⟩ := cylinders_lower a (a+16) x
  have h : 1 < S.card := by
    rw [hc]
    have p := free_count a (a+16)
    rw [Nat.add_sub_cancel_left,show cost 16 = 10 by decide +kernel] at p
    exact one_lt_pow₀ (by decide) (by omega)
  by_contra! p
  obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp h
  exact hne (hd y hy z hz ((p y (hs y hy)).trans (p z (hs z hz)).symm))

theorem contract {s C : ℝ} (hc : 0 < C) (g : Fast μ s C) (x : Stream) (a : ℕ) :
    (1 + (C * ((16:ℝ)^16)^s)⁻¹) * mass μ x (a+16) ≤ mass μ x a := by
  obtain ⟨y,h,hg⟩ := other_child x a
  have hi : tube x (a+16) ∪ tube y (a+16) ⊆ tube x a :=
    Set.union_subset (tube_sub (Same.refl _ _) (Nat.le_add_right _ _))
      (tube_sub h (Nat.le_add_right _ _))
  have v := measureReal_mono (μ := μ) hi
  rw [measureReal_union (tube_disjoint hg).symm
      (compact_K.isClosed.inter isClosed_closedBall).measurableSet] at v
  have h₁ := g y a 16
  rw [mass_eq h] at h₁
  rw [add_mul,one_mul]
  refine le_trans (add_le_add le_rfl ?_) v
  change _ ≤ mass μ y (a+16)
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (mass_mono (Same.refl _ _) (Nat.le_add_right _ _)).trans h₁

theorem narrow_of_fast {s C : ℝ} (hc : 0 < C) (g : Fast μ s C) :
    ∃ k, 2 ≤ k ∧ Narrow μ k := by
  let q := 1 + (C * ((16:ℝ)^16)^s)⁻¹
  have qh : 1 < q := by unfold q; exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt 8 qh
  have h (x : Stream) (a n : ℕ) :
      q ^ n * mass μ x (a+16*n) ≤ mass μ x a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.mul_succ,← Nat.add_assoc,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (contract hc g x (a+16*n))
        (pow_nonneg (zero_le_one.trans qh.le) _)).trans ih
  refine ⟨16*(m+1),by omega,?_⟩
  intro x a
  exact (mul_le_mul_of_nonneg_right
      (hm.le.trans (pow_le_pow_right₀ qh.le (Nat.le_succ _))) (mass_nonneg _ _ _)).trans
    (h x a (m+1))

end Anticipation
