import LayerCriterion.Substitution

/-! Simultaneous compression in all slots, modulo a sum of maps descending in one slot. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable {ι D C W : Type*} [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    [AddCommGroup W] [Module R W]
    {f : D →ₗ[R] C} {T : MultilinearMap R (fun _ : ι => D) W}
variable (L : Lift R C) (s : R) (v : D)

lemma telescope [Fintype ι] [DecidableEq ι] (hT : Layer (fun _ => f) T)
    (S : Finset ι) (P : MultilinearMap R (fun _ : ι => D) W)
    (hP : ∀ x, P x = T (fun i => cutSlot L s v f S i (x i))) :
    P - s ^ Fintype.card ι • T ∈ Slices W (fun _ => f) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have e : P = s ^ Fintype.card ι • T := by
      ext x
      have t := T.map_smul_univ (fun _ => s) x
      rw [hP]
      simpa [cutSlot, Finset.prod_const] using t
    rw [e,sub_self]
    exact zero_mem _
  | @insert j S hj ih =>
    obtain ⟨Q,hQ⟩ := substitute L s v hT S
    have part : P - Q ∈ Slot W (fun _ => f) j := by
      intro x hx
      let y := fun i => cutSlot L s v f S i (x i)
      have eq : (fun i => cutSlot L s v f (insert j S) i (x i)) =
          Function.update y j (y j - L.val 0 • v) := by
        funext i
        by_cases e : i = j
        · subst i; simp [y,cutSlot,hj,hx]
        · simp [y,cutSlot,e]
      have ann : L.val 0 ∈ Module.annihilator R C := by simpa using L.smul 0 0
      rw [MultilinearMap.sub_apply, hP, hQ, eq,T.map_update_sub,
        Function.update_eq_self,T.map_update_smul,hT _ _ (fun _ => Module.mem_annihilator.mp ann _),
        sub_zero]
      exact sub_self _
    rw [← sub_add_sub_cancel P Q (_ • T)]
    exact add_mem (mem_iSup_of_mem (p := Slot W (fun _ => f)) j part) (ih Q hQ)

end
end LayerCriterion
