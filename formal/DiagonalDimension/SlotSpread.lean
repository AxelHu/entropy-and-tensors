import DiagonalDimension.SlotAction
import DiagonalDimension.Growth

/-! Increments at the true scale have precisely the paired variance priced by their slots. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I J : Type*} [Fintype A] [Fintype I] {t : ℕ}

namespace DIFS
variable (D : DIFS A I) (S : Finset I) (ε : ℝ) (B : Bundle t J)

omit [Fintype I] in
lemma increment_diff (hε : 0 < ε) (x : W A t) (j : J) (y z : W A t) (i : I) :
    D.increment S B x j y i - D.increment S B x j z i =
      ε * (zoom ε (D.past x (B.a j)) (D.P S) (D.block (B.a j) (B.n j) y) i -
           zoom ε (D.past x (B.a j)) (D.P S) (D.block (B.a j) (B.n j) z) i) := by
  simp only [increment,zoom,Pi.div_apply,Pi.sub_apply]
  have hr := D.Lne (D.block 0 (B.a j) x) i
  unfold past
  field_simp
  ring

lemma increment_tiny (hε : 0 < ε) (x : W A t) :
    Tiny (D.draw S ε B x) (D.increment S B x) ε := by
  intro j y z hy hz i
  have he := D.draw_maps S ε B x j
  have hy' := (D.sampled_pos S ε _ (he.positive hy)).2
  have hz' := (D.sampled_pos S ε _ (he.positive hz)).2
  have h := D.chosen_fits S ε _ _ _ _ (hy'.trans hz'.symm) i
  rw [D.increment_diff S ε B hε,abs_mul,abs_of_pos hε]
  exact mul_le_of_le_one_right hε.le h

lemma increment_axis (hε : 0 < ε) (x : W A t) (j : J) (i : I) :
    axisV (D.draw S ε B x j) (D.increment S B x j) i =
    ε^2 * axisV (D.propAt S ε (B.a j) (B.n j) x)
      (zoom ε (D.past x (B.a j)) (D.P S)) i := by
  have he := D.draw_maps S ε B x j
  simp only [axisV,spread,D.increment_diff S ε B hε,mul_pow,mean_left]
  exact congrArg (ε^2 * ·) (maps_pair _ _ he he (fun p =>
    (zoom ε (D.past x (B.a j)) (D.P S) p.1 i - zoom ε (D.past x (B.a j)) (D.P S) p.2 i)^2))

lemma increment_spread (hε : 0 < ε) (x : W A t) (j : J) :
    ∑ i, axisV (D.draw S ε B x j) (D.increment S B x j) i =
      D.weight S ε B x j := by
  simp only [D.increment_axis S ε B hε,weight,charge,score_eq,←mul_sum,propAt]

omit [Fintype I] in
lemma increment_support (x : W A t) (j : J) (y : W A t) {i : I} (hi : i ∉ S) :
    D.increment S B x j y i = 0 := by
  simp [increment,P,X,hi]

end DIFS

end DiagonalDimension
