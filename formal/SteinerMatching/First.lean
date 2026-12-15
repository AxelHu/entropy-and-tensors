import SteinerMatching.Table

/-! First moment estimates, including the adaptive small-triple refinement. -/
noncomputable section
open Finset
namespace SteinerMatching.Table
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)
variable (a : Table ι)
set_option maxHeartbeats 1000000

lemma simple : 9/2*a.Z*a.W ≤ a.defect := by
  let w := fun i => (a.r i)⁻¹
  have hl := price_weight a.nonneg a.sides w (b:=0)
    (fun _ _ => sum_nonneg fun i _ => (inv_pos.mpr (a.pos i)).le)
  have hu : total (fun i j => 3/2*(price a.z i j*(w i+w j))) ≤ a.defect := by
    apply total_mono
    intro i j
    by_cases h : i=j
    · subst j; simp [off]
    rw [← mul_assoc]
    simpa only [off,if_neg h,w] using (a.edge i j).loss_simple
  rw [total_mul] at hu
  unfold Z W
  unfold w at hl hu
  linarith only [hu,hl]

lemma strong (b : ℝ) (hb : a.W ≤ b) :
    2*a.Z*(3*a.W+(k-6)*radius k b)-a.Z^2*b^2/4 ≤ a.defect := by
  let w := fun i => (a.r i)⁻¹
  have hl := price_weight a.nonneg a.sides w
    (fun s hs => lower_side a.pos a.norm s hs hb)
  have hu : total (fun i j => 2*(price a.z i j*(w i+w j))-
      a.Z*(price a.z i j*(w i*w j))) ≤ a.defect := by
    apply total_mono
    intro i j
    by_cases h : i=j
    · subst j; simp [off]
    have hp := (a.edge i j).price
    have hp' := price_le a.nonneg i j
    have hw : 0 ≤ w i*w j := mul_nonneg (inv_pos.mpr (a.pos i)).le (inv_pos.mpr (a.pos j)).le
    have hs := (a.edge i j).loss_strong
    simp only [off,if_neg h]
    change 2*price a.z i j*(w i+w j)-price a.z i j^2*w i*w j ≤ _ at hs
    change price a.z i j ≤ a.Z at hp'
    linarith only [hs,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp' hp) hw]
  rw [total_sub,total_mul,total_mul] at hu
  have hq := mul_le_mul_of_nonneg_left (price_sq a.nonneg w) a.Z_nonneg
  have hr := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((sq_nonneg k).trans a.W_lower) hb 2) (sq_nonneg a.Z)
  unfold W Z at *
  unfold w at hl hu hq
  linarith only [hu,hl,hq,hr]

lemma first {d : ℝ} (hv : bill d a.Z*a.W ≤ a.variance) :
    a.W*den d a.Z (9/2) ≤ k*(k-2) := by
  unfold den
  linarith only [a.first_id,a.simple,hv]

lemma next {d : ℝ} (hv : bill d a.Z*a.W ≤ a.variance) (b : ℝ) (hb : a.W ≤ b) :
    a.W*den d a.Z 6 ≤ k*(k-2)-2*a.Z*(k-6)*radius k b+a.Z^2*b^2/4 := by
  unfold den
  linarith only [a.first_id,a.strong b hb,hv]

end SteinerMatching.Table
