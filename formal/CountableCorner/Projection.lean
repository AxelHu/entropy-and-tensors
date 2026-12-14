import CountableCorner.Regular

/-! Finite-row kernels project on a regular piece. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

namespace RegularOn
variable (h : RegularOn e)
include h

lemma finite_proj (s : Finset (Seq R)) :
    ∃ P : Seq R →ₗ[R] Seq R, (∀ x, e • P x = P x) ∧
      ∀ x, P x = 0 ↔ e • x ∈ span R (s : Set (Seq R)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨e • LinearMap.id,fun x => ?_,fun x => ?_⟩
    · rw [LinearMap.smul_apply,←mul_smul,h.square]
    simp
  | @insert y s _ ih =>
    obtain ⟨P,hP,k⟩ := ih
    obtain ⟨L,hL⟩ := h.compress (P y) (hP y)
    refine ⟨P - (L.comp P).smulRight (P y),fun x => ?_,fun x => ?_⟩
    · change e • (P x - L (P x) • P y) = _
      rw [smul_sub,smul_comm e (L (P x)),hP,hP];rfl
    change P x - L (P x) • P y = 0 ↔ _
    rw [Finset.coe_insert,span_insert,Submodule.mem_sup]
    constructor
    · intro hx
      refine ⟨e • (L (P x) • y),mem_span_singleton.mpr ⟨e * L (P x),mul_smul _ _ _⟩,
        e • (x - L (P x) • y),(k _).mp (by rw [map_sub,map_smul];exact hx),?_⟩
      rw [smul_sub,add_sub_cancel]
    rintro ⟨z,hz,w,hw,eq⟩
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
    have pw : P w = 0 := (k _).mpr (smul_mem _ _ hw)
    have m := congrArg P eq
    rw [map_add,map_smul,pw,add_zero,map_smul,hP] at m
    rw [←m,map_smul,smul_eq_mul,mul_smul,hL,sub_self]

lemma finite_ann (x : Seq R) (s : Finset (Seq R)) :
    ∃ a : R, ∀ r : R, (e*r) • x ∈ span R (s : Set (Seq R)) ↔ a ∣ r := by
  obtain ⟨P,hP,k⟩ := h.finite_proj s
  obtain ⟨L,hL⟩ := h.compress (P x) (hP x)
  refine ⟨1 - L (P x),?_⟩
  intro r
  rw [mul_smul,←k,map_smul]
  constructor
  · intro hr
    have w := congrArg L hr
    rw [map_smul,map_zero,smul_eq_mul,mul_comm] at w
    exact ⟨r,by rw [sub_mul,one_mul,w,sub_zero]⟩
  rintro ⟨a,rfl⟩
  rw [mul_comm,mul_smul,sub_smul,one_smul,hL,sub_self,smul_zero]

end RegularOn
end
end CountableCorner
