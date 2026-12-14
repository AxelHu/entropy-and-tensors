import SlidingPencil.Columns

/-! The one original observation and its ambient cost. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

namespace Sharp
variable {M d : ℕ} [NeZero p]

theorem onto (p M d : ℕ) [NeZero p] : Function.Surjective (marker p M d) := by
  intro a
  let i : Fin (d+1) := ⟨d,Nat.lt_succ_self _⟩
  let x : Family p M d := fun j => if j=i then a.val else 0
  refine ⟨x,?_⟩
  change (∑ j : Fin (d+1), ((p^(d-j.val)*(x j).val:ℕ):Target p M d)) = a
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · have h : a.val < p^(M+2*i.val+1) :=
      lt_of_lt_of_le (ZMod.val_lt a)
        (Nat.pow_le_pow_right (NeZero.pos p) (show M+d+1 ≤ M+2*i.val+1 by simp [i];omega))
    simp only [x, if_pos rfl,ZMod.val_natCast,Nat.mod_eq_of_lt h]
    simp [i]
  intro j _ hj
  simp [x,hj]

lemma family_card (p M d : ℕ) :
    Nat.card (Family p M d) = p^((d+1)*(M+d+1)) := by
  rw [Family,Nat.card_pi]
  simp only [Nat.card_zmod]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => M+2*i+1) (d+1)]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  rw [← Finset.mul_sum (Finset.range (d+1)) (fun i : ℕ => i) (2:ℕ)]
  have e := Finset.sum_range_id_mul_two (d+1)
  rw [Nat.add_sub_cancel] at e
  nlinarith

lemma source_cost (hp : p.Prime) : cod p (source p M d) = ((M+d+1:ℕ):ℝ) := by
  have e := BiasCompression.split (marker p M d).toIntLinearMap
  rw [LinearMap.range_eq_top.mpr (onto p M d),vol_top] at e
  rw [cod,source,e,add_sub_cancel_left,vol,Target,Nat.card_zmod,Nat.cast_pow,Real.log_pow]
  exact mul_div_cancel_right₀ _ (lg_pos hp).ne'

lemma total_cost (hp : p.Prime) :
    cod p (⊥ : Submodule ℤ (Family p M d)) = (1+(d:ℝ)) * cod p (source p M d) := by
  rw [source_cost hp,cod,vol_bot,sub_zero,vol,family_card,Nat.cast_pow,Real.log_pow,
    mul_div_cancel_right₀ _ (lg_pos hp).ne',Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_comm (d:ℝ)]

end Sharp
end
end SlidingPencil
