import AnalyticThickness.Crossing
import AnalyticThickness.Interpolation

/-! Explicit grid estimates for a history of jets. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section
namespace History

theorem estimates {N : ℕ} (h : History N) (L m : ℕ) (hL : 3 ≤ L)
    (ratio : 4*h.b ≤ h.a*L) :
    let j := h.j₀ * L^(2*m)
    let C := 2*h.b*L/h.a
    let κ := C / (C+1/2)
    let B := κ^m * (h.b*h.j₀*N) + 4*h.Q
    0 ≤ κ ∧ κ < 1 ∧
    (∑ t ∈ range N, if h.H*(j:ℝ)^2 ≤ h.d (j-h.j₀) t then h.u t else 0) ≤ B ∧
    ∀ T : ℝ, 0 ≤ T → T + h.H*(j:ℝ)^2 + h.b*j + B < ∑ t ∈ range N, h.u t →
      ∃ t < N, h.d (j-h.j₀) t < h.H*(j:ℝ)^2 ∧ T ≤ ∑ i ∈ range t, h.u i ∧
        (∑ i ∈ range t, h.u i) ≤ T + h.H*(j:ℝ)^2 + h.b*j + B := by
  let l := h.levels L hL ratio
  have eq : l.B 0 = h.b*h.j₀ := by
    change h.b * ((h.j₀ * L^0 : ℕ) : ℝ) = _
    simp
  refine ⟨l.range_factor.1,l.range_factor.2,?_,?_⟩
  · have hb := l.budget m
    rw [eq] at hb
    exact hb
  · intro T hT hN
    have p : T + l.U (2*m) + l.B (2*m) + (l.factor^m * (h.b*h.j₀*N) + 4*h.Q) <
        l.depth N := hN
    have q := l.budget_crossing m hT
    rw [eq, add_assoc (T + l.U (2*m) + l.B (2*m)) _ (4*l.Q)] at q
    exact q p

end History

namespace Newton

theorem powers (t : ℕ → ℂ) (z : ℂ) (j n : ℕ) :
    diff t (fun i => z^i) j n = (∏ i ∈ range j, (z-t i)) * z^n := by
  induction j generalizing n with
  | zero => rw [diff,prod_range_zero,one_mul]
  | succ j ih =>
    rw [diff, ih, ih,prod_range_succ,pow_succ]
    ring

theorem representation (t d : ℕ → ℂ) (z : ℂ) (h : ℕ) :
    (∑ i ∈ range h, monomial t d h i * z^i) =
      ∑ j ∈ range h, d j * ∏ i ∈ range j, (z-t i) := by
  rw [← expansion t (fun i => z^i) d h]
  unfold applyAt
  apply sum_congr rfl
  intro i _
  rw [powers,pow_zero,mul_one]


theorem kernel_polynomial {t : ℕ → ℂ} {u : ℝ} {h : ℕ} (hu : 0 ≤ u) (ht : Good t (h+1))
    (z : ℂ) :
    ((u:ℂ)+z) * (∑ j ∈ range (h+1), coef t u j * ∏ i ∈ range j, (z - t i)) =
      (1+u)*z + err t u h * (∏ i ∈ range (h+1), (z - t i)) := by
  have p := shift (fun i => z^i) 0 hu ht
  simp only [applyAt,powers,pow_zero,mul_one,zero_add,pow_one,←mul_assoc,←sum_mul] at p
  rw [add_mul, mul_comm z]
  exact p

end Newton
end

end AnalyticThickness
