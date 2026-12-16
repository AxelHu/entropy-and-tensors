import Staircase.Maps

/-! Uniform contraction and the inverse bound, globally and in both coordinates. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

noncomputable section

lemma components (x y : E) :
    |x.1-y.1| ≤ dist x y ∧ |x.2-y.2| ≤ dist x y := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact ⟨le_max_left _ _,le_max_right _ _⟩

lemma shear_bound (x y : E) :
    |stair x.2 - stair y.2| ≤ |x.2-y.2| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using stair_lip.dist_le_mul x.2 y.2

lemma F_contract (x y : E) : dist (F x) (F y) ≤ dist x y / 8 := by
  obtain ⟨p,q⟩ := components x y
  rw [abs_le] at p q
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  dsimp [F,b,r]
  constructor <;> constructor <;> linarith

lemma G_contract (x y : E) : dist (G x) (G y) ≤ dist x y / 8 := by
  obtain ⟨p,q⟩ := components x y
  have a := (shear_bound x y).trans q
  rw [abs_le] at p q a
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  dsimp [G,b,r]
  constructor <;> constructor <;> linarith

lemma F_reverse (x y : E) : dist x y ≤ 8192*dist (F x) (F y) := by
  obtain ⟨p,q⟩ := components (F x) (F y)
  have h := dist_nonneg (x:=F x) (y:=F y)
  rw [abs_le] at p q
  let t := dist (F x) (F y)
  change dist x y ≤ 8192*t
  change 0 ≤ t at h
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  dsimp [F,b,r] at p q
  unfold t at *
  dsimp [F,b,r] at *
  constructor <;> constructor <;> linarith

lemma G_reverse (x y : E) : dist x y ≤ 8192*dist (G x) (G y) := by
  obtain ⟨p,q⟩ := components (G x) (G y)
  rw [abs_le] at p q
  have a : |stair x.2 - stair y.2| ≤ 16*dist (G x) (G y) := by
    refine (shear_bound x y).trans ?_
    rw [abs_le]
    dsimp [G,b,r] at *
    constructor <;> linarith
  rw [abs_le] at a
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  dsimp [G,b,r] at *
  constructor <;> constructor <;> linarith

lemma F_cont : Continuous F := by
  suffices LipschitzWith 1 F from this.continuous
  exact LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one,one_mul]
    linarith [F_contract x y, dist_nonneg (x:=x) (y:=y)]

lemma G_cont : Continuous G := by
  suffices LipschitzWith 1 G from this.continuous
  exact LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one,one_mul]
    linarith [G_contract x y, dist_nonneg (x:=x) (y:=y)]
end

end Staircase
