import SlidingPencil.Lift

/-! A rectangular array of two filtrations: the old quotient height and
the extra p-divisibility requested. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def tile (p : ℕ) (U : Submodule ℤ X) (i j : ℕ) : Submodule ℤ X :=
  depth p i U ⊔ depth p (i+j) ⊥

def prior (p : ℕ) (U : Submodule ℤ X) (j : ℕ) : ℕ → Submodule ℤ X
  | 0 => ⊤
  | i+1 => depth p 1 (tile p U i j)

def frame (p : ℕ) (U : Submodule ℤ X) (d i j : ℕ) : Submodule ℤ X :=
  tile p U (i+1) (j-1) ⊓ prior p U j i ⊓
    (if j < d then tile p U i (j+1) else ⊤)

def fee (p : ℕ) (U : Submodule ℤ X) (d i j : ℕ) :=
  cod p (tile p U i j) - cod p (frame p U d i j)

variable {i j d : ℕ}

lemma tile_up (U : Submodule ℤ X) (hj : 0 < j) :
    tile p U (i+1) (j-1) = depth p (i+1) U ⊔ depth p (i+j) ⊥ := by
  rw [tile,show i+1+(j-1) = i+j by omega]

lemma tile_prior (U : Submodule ℤ X) (i j : ℕ) :
    tile p U i j ≤ prior p U j i := by
  cases i with
  | zero => simp [prior]
  | succ i =>
    rw [prior,tile]
    apply sup_le
    · rw [depth_add]
      exact depth_mono le_sup_left _
    rw [show i+1+j=i+j+1 by omega,depth_add]
    exact depth_mono le_sup_right _

lemma tile_frame (U : Submodule ℤ X) (hj : 0 < j) :
    tile p U i j ≤ frame p U d i j := by
  refine le_inf (le_inf ?_ (tile_prior U i j)) ?_
  · rw [tile_up U hj,tile]
    exact sup_le_sup_right (depth_incr U (by omega)) _
  split_ifs
  · exact sup_le_sup_left (depth_incr _ (by omega : i+j ≤ i+(j+1))) _
  exact le_top

lemma tile_cut [Finite X] (hp : p.Prime) (U : Submodule ℤ X) (d i j : ℕ) (hj : 0 < j) :
    ∃ K ≤ U, frame p U d i j ⊓ depth p (i+j) K ≤ tile p U i j ∧
      cod p K - cod p U ≤ ((i+j:ℕ):ℝ) * fee p U d i j := by
  apply power_budget hp _ (tile_frame U hj) _ (le_sup_right)
  · exact le_trans (show U ≤ depth p i U from fun _ hx => U.nsmul_mem hx _) le_sup_left
  apply le_trans (inf_le_left.trans inf_le_left)
  rw [tile_up U hj]
  exact sup_le (depth_incr U (by omega)) (depth_mono bot_le _)

end
end SlidingPencil
