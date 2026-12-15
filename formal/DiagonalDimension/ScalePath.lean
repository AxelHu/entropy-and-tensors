import DiagonalDimension.LadderBill

/-! A fixed shrinkage factor is not required: the path may be any sequence of signed products. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω K : Type*} [Fintype I] [Fintype Ω]

structure ScalePath (I : Type*) (M : ℕ) where
  r : ℕ → I → ℝ
  start : ∀ i, r 0 i = 1
  nz : ∀ j i, r j i ≠ 0
  fast : ∀ j i, 2*|r (j+1) i| ≤ |r j i|
  slow : ∀ j i, |r j i| ≤ (M:ℝ)*|r (j+1) i|

def zoom (ε : ℝ) (r : I → ℝ) (Y : Ω → I → ℝ) (x : Ω) (i : I) := Y x i / ε / r i

namespace ScalePath
variable {M : ℕ} (P : ScalePath I M) (Y : Ω → I → ℝ) (ε : ℝ)

omit [Fintype Ω] [Fintype I] in
lemma zoom_diff (j : ℕ) (x y : Ω) (i : I) :
    |zoom ε (P.r j) Y x i - zoom ε (P.r j) Y y i| =
      |Y x i / ε - Y y i / ε| / |P.r j i| := by
  rw [zoom,zoom,←sub_div,abs_div]

def ladder : Ladder Ω I where
  val j := zoom ε (P.r j) Y
  grow j x y i := by
    rw [P.zoom_diff,P.zoom_diff,←mul_div_assoc,
      div_le_div_iff₀ (abs_pos.mpr (P.nz _ _)) (abs_pos.mpr (P.nz _ _))]
    exact le_trans (le_of_eq (by ring :
      (2*|Y x i / ε - Y y i / ε|) * |P.r (j+1) i| =
      |Y x i / ε - Y y i / ε| * (2 * |P.r (j+1) i|)))
      (mul_le_mul_of_nonneg_left (P.fast _ _) (abs_nonneg _))

omit [Fintype Ω] [Fintype I] in
lemma ladder_steps : (P.ladder Y ε).Scales M := by
  intro j x y i
  simp only [ladder,P.zoom_diff]
  rw [←mul_div_assoc,div_le_div_iff₀ (abs_pos.mpr (P.nz _ _)) (abs_pos.mpr (P.nz _ _))]
  exact (mul_le_mul_of_nonneg_left (P.slow j i) (abs_nonneg _)).trans_eq (by ring)

omit [Fintype Ω] [Fintype I] in
lemma ladder_reads (m : ℕ) : (P.ladder Y ε).Reads Y m := by
  intro j x y e
  funext i
  have he := congrFun e i
  simp only [familySum,sum_apply] at he
  simp only [familySum,ladder,zoom,sum_apply,div_eq_mul_inv,←sum_mul,he]

omit [Fintype Ω] [Fintype I] in
lemma start_tags : tags ((P.ladder Y ε).val 0) = tags (fun x i => Y x i / ε) := by
  funext x i
  simp [ladder,tags,tag,zoom,P.start]

end ScalePath

end DiagonalDimension
