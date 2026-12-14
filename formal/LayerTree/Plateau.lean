import TwinFiltration.Slices
import TwinFiltration.Forward

/-! Recovering finite layers from the strict drops of the rank sequence. -/
namespace LayerTree
open LayerPacking Submodule BiasCompression SlidingPencil
noncomputable section
variable {p n d e a b : ℕ} {X : Type*} [AddCommGroup X] [Finite X]

lemma same_cod (hp : p.Prime) {V U : Submodule ℤ X} (h : V ≤ U)
    (c : cod p V ≤ cod p U) : V = U := by
  unfold cod at c
  have e := (div_le_div_iff_of_pos_right (lg_pos hp)).mp c
  have k : Nat.card U ≤ Nat.card V := by
    have f : vol U ≤ vol V := by linarith
    have r := (Real.log_le_log_iff (pos U) (pos V)).mp f
    exact_mod_cast r
  have k' : (U : Set X).ncard ≤ (V : Set X).ncard := by
    rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq];exact k
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le h k')

def grade (p : ℕ) (U : Submodule ℤ X) (n : ℕ) := dropP p (depth p n U)

omit [Finite X] in
lemma grade_eq (U : Submodule ℤ X) (n : ℕ) :
    grade p U n = cod p (depth p n U) - cod p (depth p (n+1) U) := by
  rw [grade,dropP,depth_add]

lemma grade_decreases (U : Submodule ℤ X) : Antitone (grade p U) :=
  fun _ _ h => drop_anti (depth_incr U h)

lemma plateau (hp : p.Prime) (U : Submodule ℤ X) {i j : ℕ}
    (h : grade p U i ≤ grade p U (i+j)) :
    depth p i U ⊔ (depth p (i+j+1) U).map (scale p j) = depth p (i+1) U := by
  have h₁ : (depth p (i+j+1) U).map (scale p j) ≤ depth p (i+1) U := by
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ depth p j (depth p (i+1) U)
    rwa [←depth_add,show i+1+j=i+j+1 by omega]
  apply same_cod hp (sup_le (depth_incr U (Nat.le_succ i)) h₁)
  have he : (depth p i U).comap (scale p j) = depth p (i+j) U := (depth_add U i j).symm
  have r := rk_ker (depth p (i+j+1) U) (depth p i U) (scale p j)
  rw [rk,he,inf_eq_right.mpr (depth_incr U (Nat.le_succ _))] at r
  rw [grade_eq,grade_eq,cod,cod,cod,cod,←sub_div,←sub_div,
    div_le_div_iff_of_pos_right (lg_pos hp)] at h
  rw [cod,cod,div_le_div_iff_of_pos_right (lg_pos hp)]
  linarith

end
end LayerTree
