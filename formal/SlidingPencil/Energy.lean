import SlidingPencil.Stair

/-! Horizontal and vertical charges are complementary parts of the same layer. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def insideFee (p : ℕ) (U : Submodule ℤ X) (i j : ℕ) :=
  cod p (depth p i U) - cod p (depth p (i+1) U ⊓ tile p U i j)

def outsideFee (p : ℕ) (U : Submodule ℤ X) (i j : ℕ) :=
  cod p (depth p (i+1) U ⊓ tile p U i j) - cod p (depth p (i+1) U)

variable [Finite X] {i j d : ℕ}

lemma inside_nonneg (U : Submodule ℤ X) (i j : ℕ) : 0 ≤ insideFee p U i j :=
  sub_nonneg.mpr (cod_anti (le_inf (depth_incr U (by omega)) le_sup_left))

lemma energy_eq (U : Submodule ℤ X) (hj : 0 < j) :
    fee p U d i j =
      cod p (depth p (i+1) U ⊓ tile p U i j) - cod p (depth p (i+1) U ⊓ frame p U d i j) := by
  let D := depth p (i+1) U
  have hs : D ⊔ tile p U i j = D ⊔ frame p U d i j := by
    apply le_antisymm (sup_le_sup_left (tile_frame U hj) _) (sup_le le_sup_left ?_)
    apply le_trans (inf_le_left.trans inf_le_left)
    rw [tile_up U hj]
    exact sup_le_sup_left le_sup_right _
  have h₁ := modulus D (tile p U i j)
  have h₂ := modulus D (frame p U d i j)
  rw [hs] at h₁
  unfold fee cod;rw [←sub_div,←sub_div]
  congr 1;unfold D at *;linarith

lemma horizontal (U : Submodule ℤ X) (hj : 0 < j) :
    fee p U d (i+1) j ≤ insideFee p U i j - insideFee p U (i+1) j := by
  rw [energy_eq U hj]
  unfold insideFee
  have h : cod p (depth p (i+1) U) -
      cod p (depth p (i+1+1) U ⊓ frame p U d (i+1) j) ≤
      cod p (depth p i U) - cod p (depth p (i+1) U ⊓ tile p U i j) := by
    apply gap_inject _ _ _ _ 1
      (le_inf (depth_incr U (by omega)) le_sup_left)
    · intro x hx
      exact ⟨(show x ∈ depth p 1 (depth p (i+1) U) by rw [←depth_add];exact hx.1),
        show x ∈ depth p 1 (tile p U i j) from hx.2.1.2⟩
    rw [←depth_add]
    exact inf_le_right
  linarith

lemma vertical (U : Submodule ℤ X) (hj : 0 < j) (h : j < d) :
    fee p U d i j ≤ outsideFee p U i j - outsideFee p U i (j+1) := by
  rw [energy_eq U hj]
  have hf : frame p U d i j ≤ tile p U i (j+1) := by
    unfold frame;rw [if_pos h];exact inf_le_right
  unfold outsideFee
  linarith [cod_anti (p:=p) (inf_le_inf_left (depth p (i+1) U) hf)]

lemma last_row (U : Submodule ℤ X) (hj : 0 < j) :
    fee p U d i j ≤ outsideFee p U i j := by
  rw [energy_eq U hj]
  exact sub_le_sub_left (cod_anti inf_le_left) _

end
end SlidingPencil
