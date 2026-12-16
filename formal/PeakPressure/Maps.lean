import PeakPressure.Clocks

/-! Signed triangular maps, including translating or reflecting either coordinate. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

structure Family (ι : Type*) where
  a : ι → ℝ
  b : ι → ℝ
  c : ι → ℝ
  u : ι → ℝ
  v : ι → ℝ
  A : ι → ℝ
  B : ι → ℝ
  ratioA : ∀ i, |a i| = dy (-A i)
  ratioB : ∀ i, |b i| = dy (-B i)

namespace Family
variable (L : Family ι)
def letter (i : ι) (p : ℝ × ℝ) : ℝ × ℝ :=
  (L.a i * p.1 + L.u i, L.c i * p.1 + L.b i * p.2 + L.v i)

def draw (w : List ι) (p : ℝ × ℝ) : ℝ × ℝ := w.foldr L.letter p

@[simp] theorem draw_cons (i : ι) (w : List ι) (p : ℝ × ℝ) :
    L.draw (i :: w) p = L.letter i (L.draw w p) := rfl

@[simp] theorem draw_app (w z : List ι) (p : ℝ × ℝ) :
    L.draw (w ++ z) p = L.draw w (L.draw z p) := List.foldr_append

theorem horiz (w : List ι) (p q : ℝ × ℝ) :
    |(L.draw w p).1 - (L.draw w q).1| = dy (-total L.A w) * |p.1-q.1| := by
  induction w with
  | nil => simp [draw, total]
  | cons i w ih =>
    rw [draw_cons, draw_cons, letter, letter]
    simp only [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, ih, L.ratioA, total]
    rw [neg_add, dy_add, mul_assoc]

theorem excess_cons (i : ι) (w : List ι) :
    peak L.A L.B w - total L.A w ≤ peak L.A L.B (i :: w) - total L.A (i :: w) := by
  rw [peak, total]
  linarith [le_max_right (L.B i + total L.B w) (L.A i + peak L.A L.B w)]

theorem one_shear {J : ℝ} (hj : 0 ≤ J) (i : ι)
    (hc : |L.c i| ≤ dy (-L.B i)*J) (w : List ι) (x : ℝ) :
    |L.c i| * (dy (-total L.A w) * |x|) ≤
      dy (-total L.B (i::w)) * (J * dy (peak L.A L.B (i::w) - total L.A (i::w)) * |x|) := by
  have h1 : -L.B i + -total L.A w ≤
      -total L.B (i::w) + (peak L.A L.B (i::w) - total L.A (i::w)) := by
    have h := L.excess_cons i w
    have h' := right_le L.A L.B w
    rw [total]
    linarith
  have hm := mul_le_mul_of_nonneg_right (dy_mono h1) (mul_nonneg hj (abs_nonneg x))
  rw [dy_add, dy_add] at hm
  refine (mul_le_mul_of_nonneg_right hc (mul_nonneg (dy_pos _).le (abs_nonneg _))).trans ?_
  linarith

theorem vertical {J : ℝ} (hj : 0 ≤ J)
    (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J) (w : List ι) (p q : ℝ × ℝ) :
    |(L.draw w p).2 - (L.draw w q).2| ≤ dy (-total L.B w) *
      (|p.2-q.2| + (w.length:ℝ) * J * dy (peak L.A L.B w - total L.A w) * |p.1-q.1|) := by
  induction w with
  | nil => simp [draw, total]
  | cons i w ih =>
    rw [draw_cons, draw_cons, letter, letter]
    simp only [add_sub_add_right_eq_sub, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, L.ratioB, L.horiz]
    have he := dy_mono (L.excess_cons i w)
    have hm := mul_le_mul_of_nonneg_right he (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg w.length) hj) (abs_nonneg (p.1-q.1)))
    have ih' := ih.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (show (w.length:ℝ) * J * dy (peak L.A L.B w - total L.A w) * |p.1-q.1| ≤
        (w.length:ℝ) * J * dy (peak L.A L.B (i::w) - total L.A (i::w)) * |p.1-q.1| by
        linarith only [hm]) |p.2-q.2|) (dy_pos _).le)
    refine (add_le_add (L.one_shear hj i (hJ i) w (p.1-q.1))
      (mul_le_mul_of_nonneg_left ih' (dy_pos _).le)).trans ?_
    rw [total, neg_add, dy_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

end Family

end PeakPressure
