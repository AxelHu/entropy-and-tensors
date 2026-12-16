import AssignedGaps.Counts

/-! Fine adjustment at a single control; the selected digit works uniformly over its entire cylinder. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section

/-- The positive-step progression reaches an arbitrary phase modulo one. -/
theorem choose_pos {R : ℕ} {u : ℝ} (hu : 0 < u) (hR : 2 ≤ u*R) (x : ℝ) :
    ∃ d : ℕ, d < R ∧ ∃ z : ℤ, |x+u*d-z| ≤ u := by
  let a := ((⌈x⌉:ℝ)-x)/u
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) hu.le
  have hlt : a < R := by
    unfold a;rw [div_lt_iff₀ hu]
    linarith [Int.ceil_lt_add_one x]
  refine ⟨⌊a⌋₊, (Nat.floor_lt ha).mpr hlt,⌈x⌉,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (Nat.floor_le ha) hu.le
  have h₂ := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one a) hu
  have he : a*u = (⌈x⌉:ℝ)-x := div_mul_cancel₀ _ hu.ne'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem steer {R : ℕ} {u : ℝ} (hR : 2 ≤ |u| *R) (x : ℝ) :
    ∃ d : ℕ, d < R ∧ ∃ z : ℤ, |x+u*d-z| ≤ |u| := by
  rcases lt_trichotomy 0 u with h|h|h
  · rw [abs_of_pos h] at hR ⊢;exact choose_pos h hR x
  · rw [← h] at hR;norm_num at hR
  rw [abs_of_neg h] at hR ⊢
  obtain ⟨d,hd,z,hz⟩ := choose_pos (neg_pos.mpr h) hR (-x)
  refine ⟨d,hd,-z,?_⟩
  rw [Int.cast_neg,show x+u*d- -(z:ℝ) = -(-x + -u*d-z) by ring,abs_neg];exact hz

/-- A control with any signed step. Later digits can move by at most one step. -/
theorem phase_window {R : ℕ} {u : ℝ} (hR : 2 ≤ |u| *R) (x : ℝ) :
    ∃ d : ℕ, d < R ∧ ∃ z : ℤ, ∀ y : ℝ, |y| ≤ 1 →
          |x+u*(d+y)-z| ≤ 2*|u| := by
  obtain ⟨d,hd,z,h⟩ := steer hR x
  refine ⟨d,hd,z,fun y hy => ?_⟩
  rw [show x+u*(d+y)-z = x+u*d-z + u*y by ring,two_mul]
  exact (abs_add_le _ _).trans (add_le_add h
    (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hy))

theorem steer_macro {M B : ℕ} {Δ : ℝ} (hM : 2 ≤ M)
    (hl : 2/(M:ℝ) ≤ |Δ|) (hu : |Δ| ≤ 2) (x : ℝ) :
    ∃ d : ℕ, d < M^(B+1) ∧ ∃ z : ℤ, ∀ y : ℝ, |y| ≤ 1 →
          |x+Δ/(M:ℝ)^B*(d+y)-z| ≤ 4/(M:ℝ)^B := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hx : |Δ/(M:ℝ)^B| = |Δ|/(M:ℝ)^B := by rw [abs_div,abs_of_pos (by positivity : 0 < (M:ℝ)^B)]
  have hr : 2 ≤ |Δ/(M:ℝ)^B| * ((M^(B+1):ℕ):ℝ) := by
    rw [hx,Nat.cast_pow,pow_succ,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact (div_le_iff₀ hm).mp hl
  obtain ⟨d,hd,z,h⟩ := phase_window hr x
  refine ⟨d,hd,z,fun y hy => (h y hy).trans ?_⟩
  rw [hx,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
end

end AssignedGaps
