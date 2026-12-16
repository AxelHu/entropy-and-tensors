import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Equality in the ordered entropy bound, with the tie at dimension two. -/
namespace OrientationRates

/-- H = X+Y where X = min(s,1)A, Y = max(s-1,0)B.
In the case X=A the column A+y controls the faster-coordinate test;
otherwise Y=0. The equation is the dimension equality times A*B. -/
theorem ordered_test {A B X Y h x y : ℝ} (hA : 0 < A) (hB : A ≤ B)
    (branch : Y = 0 ∨ X = A) (hx : X ≤ A) (hy : Y ≤ B)
    (hr : x ≤ h) (ht : h ≤ X+Y) (hn : 0 ≤ y)
    (tie : A = B → X = A ∧ Y = B ∧ x = y)
    (sub : h ≤ x+y) :
    (B-A)*min x A + A*min (min h (B+x)) (min (A+y) (A+B)) =
        (B-A)*X + A*(X+Y) ↔
      h = X+Y ∧ X ≤ x ∧ Y ≤ y := by
  let u := min (min h (B+x)) (min (A+y) (A+B))
  have lu : u ≤ h := le_trans (min_le_left _ _) (min_le_left _ _)
  have uy : u ≤ A+y := le_trans (min_le_right _ _) (min_le_left _ _)
  have lx : min x A ≤ X := by
    rcases branch with e | e
    · exact le_trans (min_le_left _ _) (by linarith)
    · rw [e]; exact min_le_right _ _
  constructor
  · intro eq
    change (B-A)*min x A + A*u = _ at eq
    have ux := mul_le_mul_of_nonneg_left lx (sub_nonneg.mpr hB)
    have hu : X+Y ≤ u := le_of_mul_le_mul_left (by linarith only [eq,ux]) hA
    have hh : h = X+Y := le_antisymm ht (hu.trans lu)
    refine ⟨hh, ?_, ?_⟩
    · rcases hB.eq_or_lt with e | lt
      · obtain ⟨e₁,e₂,e₃⟩ := tie e
        linarith only [e,e₁,e₂,e₃,sub,hh]
      · have eu : X+Y = u := le_antisymm hu (lu.trans ht)
        have : X ≤ min x A := le_of_mul_le_mul_left
          (by rw [←eu] at eq; linarith only [eq]) (sub_pos.mpr lt)
        exact this.trans (min_le_left _ _)
    · rcases branch with e | e <;> linarith
  · rintro ⟨hh,hx',hy'⟩
    have e : min x A = X := by
      rcases branch with z | z
      · rw [min_eq_left (by linarith : x ≤ A)]; linarith
      · rw [z]; exact min_eq_right (by linarith)
    have eu : X+Y ≤ u :=
      le_min (le_min hh.ge (by linarith)) (le_min (by linarith) (by linarith))
    change (B-A)*min x A + A*u = _
    rw [e,le_antisymm (lu.trans ht) eu]

end OrientationRates
