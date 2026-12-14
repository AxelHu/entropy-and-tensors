import LayerCriterion.Image

/-! Splitting the image of the corner already forces comparability at
each maximal ideal. A diagonal two-generator test suffices. -/
namespace LayerCriterion.Box
open Submodule PiTensorProduct
noncomputable section
variable {R : Type*} [CommRing R]
variable (a b : R)

abbrev left : Ideal R := Ideal.span {a}
abbrev box : Submodule R (R × R) := Submodule.prod (left a) (left b)
abbrev q (_ : Bool) := (box a b).mkQ
abbrev floor : Ideal R := left a ⊓ left b

lemma finite : Module.FinitePresentation R ((R × R) ⧸ box a b) :=
  Module.finitePresentation_of_surjective _ (box a b).mkQ_surjective (by
    rw [ker_mkQ]
    apply fg_def.mpr
    refine ⟨{(a,0),(0,b)}, Set.toFinite _,le_antisymm (span_le.mpr ?_) ?_⟩
    · rintro _ (rfl|h)
      · exact ⟨Ideal.mem_span_singleton.mpr dvd_rfl,(left b).zero_mem⟩
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact ⟨(left a).zero_mem,Ideal.mem_span_singleton.mpr dvd_rfl⟩
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp (show x ∈ left a from hx)
      obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp (show y ∈ left b from hy)
      rw [mem_span_insert]
      refine ⟨u,v • ((0,b) : R × R),mem_span_singleton.mpr ⟨v,rfl⟩,?_⟩
      simp [Prod.smul_mk,mul_comm])

def pair : MultilinearMap R (fun _ : Bool => R × R) R where
  toFun x := (x false).1 * (x true).2
  map_update_add' := by
    intro d x i u v
    cases i <;> simp [add_mul,mul_add]
  map_update_smul' := by
    intro d x i r u
    cases i <;> simp only [Function.update_self,Function.update_of_ne (by simp : true ≠ false),
      Function.update_of_ne (by simp : false ≠ true), Prod.smul_fst, Prod.smul_snd,smul_eq_mul] <;> ac_rfl

def test := (floor a b).mkQ.compMultilinearMap pair

lemma kills : (corner (q a b)).ker ≤ (lift (test a b)).ker := by
  have L : port (q a b) false ≤ Submodule.comap (lift pair) (left a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [q,mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
    change lift pair (tprod R x) ∈ left a
    rw [lift.tprod]
    exact (left a).mul_mem_right _ hx.1
  have M : port (q a b) true ≤ Submodule.comap (lift pair) (left b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [q,mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
    change lift pair (tprod R x) ∈ left b
    rw [lift.tprod]
    exact (left b).mul_mem_left _ hx.2
  have e : lift (test a b) = (floor a b).mkQ.comp (lift pair) := by
    apply PiTensorProduct.ext;ext x
    simp only [test,LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,lift.tprod]
  intro z hz
  rw [e,LinearMap.mem_ker,LinearMap.comp_apply,mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨L ((corner_kernel _).mp hz false), M ((corner_kernel _).mp hz true)⟩

def e : Bool → R × R
  | false => (1,0)
  | true => (0,1)

lemma fails (m : Ideal R) (hm : m.IsPrime) (n : Jordan.Incomparable m a b) :
    test a b ∉ Slices _ (q a b) := by
  intro h
  rw [Slices,iSup_bool_eq, Submodule.mem_sup] at h
  obtain ⟨Y,hy,X,hx,eq⟩ := h
  obtain ⟨u,hu⟩ := (floor a b).mkQ_surjective (X e)
  obtain ⟨v,hv⟩ := (floor a b).mkQ_surjective (Y e)
  have U : a * u ∈ floor a b := by
    rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,← smul_eq_mul,map_smul,hu,
      ← Function.update_eq_self false (e : Bool → R × R),← X.map_update_smul]
    apply hx
    rw [q,mkQ_apply,Submodule.Quotient.mk_eq_zero,Function.update_self]
    exact ⟨by simp [e,left,Ideal.mem_span_singleton],by simp [e]⟩
  have V : b * v ∈ floor a b := by
    rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,← smul_eq_mul,map_smul,hv,
      ← Function.update_eq_self true (e : Bool → R × R),← Y.map_update_smul]
    apply hy
    rw [q,mkQ_apply,Submodule.Quotient.mk_eq_zero,Function.update_self]
    exact ⟨by simp [e],by simp [e,left,Ideal.mem_span_singleton]⟩
  have u' := n.2 u (by rw [mul_comm];exact Ideal.mem_span_singleton.mp U.2)
  have v' := n.1 v (by rw [mul_comm];exact Ideal.mem_span_singleton.mp V.1)
  have w : v+u-1 ∈ floor a b := by
    rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,map_sub,map_add,hv,hu,sub_eq_zero,
      ← MultilinearMap.add_apply,eq]
    simp [test,pair,e]
  have a' := n.1 a (dvd_mul_right a b)
  have z : v+u-1 ∈ m := m.mem_of_dvd (Ideal.mem_span_singleton.mp w.1) a'
  exact hm.one_notMem (by simpa using m.sub_mem (m.add_mem v' u') z)

end
end LayerCriterion.Box
