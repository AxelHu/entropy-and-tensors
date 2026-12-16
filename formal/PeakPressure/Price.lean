import PeakPressure.Mass

/-! A two-pressure identity at the maximizing split. No sign or order condition on the drift. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

variable (a b : ι → ℝ) (s d : ℝ)

def front (i : ι) : ℝ := if 1 ≤ s then (s-1)*a i+b i else s*b i

def back (i : ι) : ℝ := d*a i+(s-d)*b i

def clock (w : List ι) : ℝ := if 1 ≤ s then peak a b w else total b w

def up (w : List ι) : ℝ := clock a b s w - total b w

def depth (w : List ι) : ℝ := peak a b w - total a w

theorem depth_pos (w : List ι) : 0 ≤ depth a b w := sub_nonneg.mpr (left_le a b _)
theorem up_pos (w : List ι) : 0 ≤ up a b s w := by
  unfold up clock
  split
  · exact sub_nonneg.mpr (right_le a b _)
  · simp

theorem lower_meter (w : List ι) : clock a b s w ≤ peak a b w := by
  unfold clock
  split
  · exact le_rfl
  · exact right_le a b _

theorem total_front (v : List ι) :
    total (front a b s) v =
      if 1 ≤ s then (s-1)*total a v+total b v else s*total b v := by
  induction v with
  | nil => simp [total]
  | cons i v ih =>
    rw [total, total, total, ih]
    by_cases h : 1 ≤ s <;> simp only [front, h, ↓reduceIte] <;> ring

theorem total_back (v : List ι) :
    total (back a b s d) v = d*total a v+(s-d)*total b v := by
  induction v with
  | nil => simp [total]
  | cons i v ih =>
    rw [total, total, total, ih, back]
    ring

theorem bill {v z : List ι} (h : peak a b (v ++ z) = total a v + total b z) :
    up a b s (v++z) + d*depth a b (v++z) =
      s*clock a b s (v++z) - total (front a b s) v - total (back a b s d) z := by
  unfold up depth clock
  rw [total_front, total_back, h, total_app, total_app]
  split <;> ring

theorem step {l u : ℝ} (hl : ∀ i, l ≤ b i)
    (ha : ∀ i, a i ≤ u) (hb : ∀ i, b i ≤ u) (w : List ι) (i : ι) :
    clock a b s w + l ≤ clock a b s (w ++ [i]) ∧
    clock a b s (w ++ [i]) ≤ clock a b s w + u := by
  unfold clock
  split
  · exact step_bounds a b hl ha hb _ _
  · rw [total_app, total, total, add_zero]
    exact ⟨add_le_add_right (hl _) _, add_le_add_right (hb _) _⟩

theorem price_order (hd : 0 ≤ d) (hs : s ≤ 1+d) (A B : ℝ) :
    let P := if 1 ≤ s then (s-1)*A+B else s*B
    let Q := d*A+(s-d)*B
    (B ≤ A → P ≤ Q) ∧ (A ≤ B → Q ≤ P) := by
  dsimp only
  split
  · constructor <;> intro h <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
  · constructor <;> intro h <;> nlinarith [mul_nonneg hd (sub_nonneg.mpr h)]

end PeakPressure
