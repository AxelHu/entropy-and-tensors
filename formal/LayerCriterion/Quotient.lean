import LayerCriterion.Substitution

/-! The last pullback satisfies the layer condition for the smaller channel. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable {ι D C W : Type*} [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    [AddCommGroup W] [Module R W]
    {f : D →ₗ[R] C} {T : MultilinearMap R (fun _ : ι => D) W}
variable (L : Lift R C) (s : R) (v : D)

lemma cut_layer [Fintype ι] [DecidableEq ι] (hT : Layer (fun _ => f) T)
    (good : L.val (f v) - s ∈ Module.annihilator R C)
    (P : MultilinearMap R (fun _ : ι => D) W)
    (hP : ∀ x, P x = T (fun i => cutSlot L s v f univ i (x i))) :
    Layer (fun _ => ((R ∙ f v).mkQ.comp f)) P := by
  intro r x h
  rw [hP]
  apply hT
  intro i
  have h' := h i
  rw [LinearMap.comp_apply, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h'
  obtain ⟨a,ha⟩ := h'
  have e : a*s - r*L.val (f (x i)) ∈ Module.annihilator R C := by
    have eq := L.smul r (f (x i))
    rw [← ha] at eq
    have z := sub_mem eq (L.smul a (f v))
    rw [sub_sub_sub_cancel_left] at z
    have z' := sub_mem z ((Module.annihilator R C).mul_mem_left a good)
    rwa [mul_sub,sub_sub_sub_cancel_left] at z'
  simp only [cutSlot,mem_univ, if_true, map_sub, map_smul, smul_sub]
  rw [smul_comm r s,← ha,smul_comm s a,← mul_smul,← mul_smul, ← sub_smul]
  exact Module.mem_annihilator.mp e _

end
end LayerCriterion
