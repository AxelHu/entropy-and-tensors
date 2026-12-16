import PowerCrust.Maps3

/-! Uniform estimates for the contractions and their inverses. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

lemma components (x y : E) :
    |x.1-y.1| ≤ dist x y ∧ |x.2.1-y.2.1| ≤ dist x y ∧ |x.2.2-y.2.2| ≤ dist x y := by
  simp only [Prod.dist_eq,Real.dist_eq]
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

lemma bound {x y : E} {a : ℝ} :
    dist x y ≤ a ↔
    (-(a) ≤ x.1-y.1 ∧ x.1-y.1 ≤ a) ∧
    (-a ≤ x.2.1-y.2.1 ∧ x.2.1-y.2.1 ≤ a) ∧
    (-a ≤ x.2.2-y.2.2 ∧ x.2.2-y.2.2 ≤ a) := by
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]

lemma Qlip (x y : E) : |Q x - Q y| ≤ 2 * dist x y := by
  have ⟨a,b,_⟩ := components x y
  have c := (φ_lip x.1 y.1).trans a
  rw [abs_le] at b c
  rw [abs_le]
  unfold Q
  constructor <;> linarith

lemma F_contract (x y : E) : dist (F x) (F y) ≤ dist x y / 8 := by
  have a := bound.mp (le_refl (dist x y))
  rw [bound]
  dsimp [F,p]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma G_contract (x y : E) : dist (G x) (G y) ≤ dist x y / 8 := by
  have a := bound.mp (le_refl (dist x y))
  have b := abs_le.mp (Qlip x y)
  rw [bound]
  dsimp [G,p]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma F_reverse (x y : E) : dist x y ≤ 65536 * dist (F x) (F y) := by
  have a := bound.mp (le_refl (dist (F x) (F y)))
  rw [bound]
  dsimp [F,p] at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma G_reverse (x y : E) : dist x y ≤ 65536 * dist (G x) (G y) := by
  have a := bound.mp (le_refl (dist (G x) (G y)))
  have b : |x.1-y.1| ≤ 16 * dist (G x) (G y) := by
    rw [abs_le]
    dsimp [G,p] at *
    constructor <;> linarith
  have c := abs_le.mp ((φ_lip x.1 y.1).trans b)
  rw [bound]
  dsimp [G,p,Q] at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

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

end PowerCrust
