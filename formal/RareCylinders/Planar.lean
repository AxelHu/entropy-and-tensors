import RareCylinders.Amplification

/-! Raw analytic maps in the example and comparisons on the invariant square. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

noncomputable section

def value (m : ℕ) (p : ℝ × ℝ) := p.1^m/(1+p.1^(2*m))+p.2
def square (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1
def runA (m : ℕ) (r : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r^k*p.1,r^(2*m*k)*p.2)
def pulse (m : ℕ) (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r*value m p,1/2+r*p.1)

theorem range_value (m : ℕ) {p : ℝ × ℝ} (h : square p) :
    p.1^m/2+p.2 ≤ value m p ∧ value m p ≤ p.1^m+p.2 := by
  obtain ⟨hx,hu,_,_⟩ := h
  unfold value
  constructor
  · apply add_le_add_left
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have z : p.1^(2*m) ≤ 1 := pow_le_one₀ hx hu
    linarith
  · exact add_le_add_left (div_le_self (by positivity)
      (by linarith [show 0 ≤ p.1^(2*m) by positivity])) _

theorem range_A {p : ℝ × ℝ} (h : square p) (m k : ℕ)
    {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) : square (runA m r k p) := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  exact ⟨mul_nonneg (pow_nonneg hr.le _) hx,
    (mul_le_one₀ (pow_le_one₀ hr.le hu) hx hx'),
    mul_nonneg (pow_nonneg hr.le _) hy, mul_le_one₀ (pow_le_one₀ hr.le hu) hy hy'⟩

theorem range_pulse {p : ℝ × ℝ} (h : square p) (m : ℕ)
    {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/2) : square (pulse m r p) := by
  obtain ⟨h1,h2⟩ := range_value m h
  obtain ⟨hx,hx',hy,hy'⟩ := h
  have hh : 0 ≤ value m p := by linarith [show 0 ≤ p.1^m by positivity]
  have hh' : value m p ≤ 2 := by linarith [show p.1^m ≤ 1 from pow_le_one₀ hx hx']
  simp only [square,pulse]
  refine ⟨by positivity,?_,by positivity,?_⟩
  · nlinarith
  · nlinarith
end

end RareCylinders
