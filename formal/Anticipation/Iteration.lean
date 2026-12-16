import Anticipation.Thinning

/-! Multiply the one-block estimates on runs of a single fixed width. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Metric MeasureTheory
variable {μ : Measure ℝ} [IsFiniteMeasure μ]


theorem consecutive {e k n : ℕ} (h : ∀ j < n, width (e+j) = k) :
    start (e+n) = start e + span k*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,step,h n (by omega),ih (fun j g => h j (by omega)),
      Nat.mul_succ,Nat.add_assoc]

theorem heavy_path {k e n : ℕ} (h : ∀ j < n, width (e+j) = k) (g : Narrow μ k)
    (x : Stream) (hx : 0 < mass μ x (start e)) :
    ∃ y, Same y x (start e) ∧
      mass μ x (start e) ≤ ((2:ℝ)^dense k)^n * mass μ y (start (e+n)) := by
  induction n with
  | zero => exact ⟨x,Same.refl _ _,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,h₁⟩ := ih (fun j hj => h j (by omega))
    have hp : 0 < mass μ z (start (e+n)) :=
      pos_of_mul_pos_right (hx.trans_le h₁) (by positivity)
    obtain ⟨y,hy,h₂⟩ := heavy (h n (by omega)) g z hp
    have he := smono.monotone (Nat.le_add_right e n)
    refine ⟨y,(hy.weaken he).trans hz,?_⟩
    rw [pow_succ,mul_assoc,← Nat.add_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem light_path {k e n : ℕ} (h : ∀ j < n, width (e+j) = k) (g : Narrow μ k)
    (x : Stream) :
    ∃ y, Same y x (start e) ∧
      ((2:ℝ)^(span k + 1))^n * mass μ y (start (e+n)) ≤ mass μ x (start e) := by
  induction n with
  | zero => exact ⟨x,Same.refl _ _,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,h₁⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨y,hy,h₂⟩ := light (h n (by omega)) g z
    have he := smono.monotone (Nat.le_add_right e n)
    refine ⟨y,(hy.weaken he).trans hz,?_⟩
    rw [pow_succ,mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₁

theorem power_block (s : ℝ) (l n : ℕ) :
    ((16:ℝ)^(l*n))^s = (((16:ℝ)^l)^s)^n := by
  rw [pow_mul,← Real.rpow_natCast_mul (by positivity),mul_comm _ s,
    Real.rpow_mul_natCast (by positivity)]

theorem heavy_rate {k : ℕ} (hk : 0 < k) (g : Narrow μ k)
    (x : Stream) (hx : ∀ a, 0 < mass μ x a)
    {s C : ℝ} (hC : 0 < C) (h : Slow μ s C) :
    ((16:ℝ)^span k)^s ≤ (2:ℝ)^dense k := by
  by_contra! u
  have hq := (one_lt_div (by positivity)).mpr u
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hq
  rw [div_pow,lt_div_iff₀ (by positivity)] at hn
  obtain ⟨e,he⟩ := repeated k n hk
  obtain ⟨y,hy,h₁⟩ := heavy_path he g x (hx (start e))
  have h₂ := h y (start e) (span k*n)
  rw [power_block,←consecutive he,mass_eq hy] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ hC.le)
  rw [← mul_assoc] at h₃
  have p := pos_of_mul_pos_right ((hx _).trans_le h₁) (by positivity)
  exact (not_lt.mpr h₃) (mul_lt_mul_of_pos_right hn p)

theorem light_rate {k : ℕ} (hk : 0 < k) (g : Narrow μ k)
    (x : Stream) (hx : ∀ a, 0 < mass μ x a)
    {s C : ℝ} (hC : 0 < C) (h : Fast μ s C) :
    (2:ℝ)^(span k + 1) ≤ ((16:ℝ)^span k)^s := by
  by_contra! u
  have hq := (one_lt_div (by positivity)).mpr u
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hq
  rw [div_pow,lt_div_iff₀ (by positivity)] at hn
  obtain ⟨e,he⟩ := repeated k n hk
  obtain ⟨y,hy,h₁⟩ := light_path he g x
  have h₂ := h y (start e) (span k*n)
  rw [power_block,←consecutive he,mass_eq hy] at h₂
  have p := pos_of_mul_pos_right ((hx _).trans_le h₂) (by positivity)
  exact (not_lt.mpr (h₁.trans h₂)) (mul_lt_mul_of_pos_right hn p)

end Anticipation
