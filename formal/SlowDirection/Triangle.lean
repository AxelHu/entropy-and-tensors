import SlowDirection.Escape

/-! A determinant test requiring at most two letters, uniformly up to infinity. -/
noncomputable section
namespace SlowDirection
open Finset
open scoped Classical

variable {ι : Type*}

def wedge (x y u v : ℝ) : ℝ := x*v-u*y

theorem determinant_test (a r X Y : ι → ℝ) {i j k : ι} {m n : ℝ}
    (hn : 0 < n)
    (hxi : m ≤ |X i|) (hxk : |X k| ≤ |X i|) (hyk : n ≤ |Y k|) :
    ∃ l, min (m*n/2) (|r j-a j| * m*n/4) ≤ |wedge (X i) (Y i) (X l) (Y l)| ∨
         min (m*n/2) (|r j-a j| * m*n/4) ≤
            |wedge (X i) (Y i) (X l+a l*X i) (Y l+r l*Y i)| := by
  by_cases hyi : |Y i| ≤ n/2
  · refine ⟨k,Or.inl ((min_le_left _ _).trans ?_)⟩
    have H : |X i| * |Y k| ≤ |wedge (X i) (Y i) (X k) (Y k)| + |X k| * |Y i| := by
      rw [← abs_mul,← abs_mul]
      convert abs_add_le (wedge (X i) (Y i) (X k) (Y k)) (X k*Y i) using 2
      unfold wedge
      ring
    linarith [mul_le_mul_of_nonneg_left hyk (abs_nonneg (X i)),
      mul_le_mul hxk hyi (abs_nonneg _) (abs_nonneg _),mul_le_mul_of_nonneg_right hxi hn.le]
  · refine ⟨j,?_⟩
    have H :
        |r j-a j| * |X i| * |Y i| ≤
        |wedge (X i) (Y i) (X j+a j*X i) (Y j+r j*Y i)| +
        |wedge (X i) (Y i) (X j) (Y j)| := by
      rw [← abs_mul,← abs_mul]
      convert abs_sub (wedge (X i) (Y i) (X j+a j*X i) (Y j+r j*Y i))
                      (wedge (X i) (Y i) (X j) (Y j)) using 2
      unfold wedge
      ring
    have H' := mul_le_mul_of_nonneg_left
      (mul_le_mul hxi (le_of_not_ge hyi) (by positivity) (abs_nonneg _))
      (abs_nonneg (r j-a j))
    by_cases h : |r j-a j| * m*n/4 ≤ |wedge (X i) (Y i) (X j) (Y j)|
    · exact Or.inl ((min_le_right _ _).trans h)
    exact Or.inr ((min_le_right _ _).trans (by linarith))

/-- The starting point and its one- and two-step images already give a uniform triangle. -/
theorem short_triangle (a u r C : ι → ℝ)
    (ha : ∃ i, a i ≠ 1)
    (hr : ∃ i, r i ≠ 1)
    (hu : ∀ x : ℝ, ∃ i, u i+a i*x ≠ x)
    (hc : ∀ y : ℝ, ∃ i, C i+r i*y ≠ y)
    (hne : ∃ i, r i ≠ a i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y z : ℝ, 1 ≤ |y| + |z| →
       let X i := u i+a i*x-x
       let Y i := C i*z+r i*y-y
       ∃ i j, ε ≤ |wedge (X i) (Y i) (X j) (Y j)| ∨
              ε ≤ |wedge (X i) (Y i) (X j+a j*X i) (Y j+r j*Y i)| := by
  obtain ⟨m,hm,hx⟩ := escape_pair a u ha hu
  obtain ⟨n,hn,hy⟩ := escape_pair r C hr hc
  obtain ⟨j,hj⟩ := hne
  have hj' := abs_pos.mpr (sub_ne_zero.mpr hj)
  refine ⟨min (m*n/2) (|r j-a j| * m*n/4),lt_min (by positivity) (by positivity),?_⟩
  intro x y z hyz X Y
  obtain ⟨l,hl⟩ := hx x 1 (by rw [abs_one]; linarith [abs_nonneg x])
  have hxl : m ≤ |X l| := by simpa only [mul_one] using hl
  obtain ⟨k,hyk⟩ := hy y z hyz
  obtain ⟨i,hxi,hxk⟩ : ∃ i, m ≤ |X i| ∧ |X k| ≤ |X i| := by
    rcases le_total |X l| |X k| with h|h
    · exact ⟨k,hxl.trans h,le_rfl⟩
    · exact ⟨l,hxl,h⟩
  exact ⟨i,determinant_test a r X Y (j := j) hn hxi hxk hyk⟩

end SlowDirection
