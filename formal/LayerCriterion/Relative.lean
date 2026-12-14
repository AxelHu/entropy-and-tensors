import LayerCriterion.Cyclic

/-! Lifting the cyclic piece through a relatively divisible submodule. -/
namespace LayerCriterion
open Submodule Chase
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]

def RelDiv (H : Submodule R M) : Prop :=
  ∀ (r : R) (x : M), r • x ∈ H → ∃ y ∈ H, r • y = r • x

lemma enlarge (h : Arithmetic R) (d : Stops R) {H : Submodule R M} (hd : RelDiv H)
    (ne : H ≠ ⊤) :
    ∃ z : M, z ∉ H ∧ (∀ r : R, r • z ∈ H → r • z = 0) ∧ RelDiv (H ⊔ R ∙ z) := by
  obtain ⟨y,hy⟩ : ∃ y, y ∉ H := by
    by_contra! t
    exact ne (eq_top_iff.mpr fun x _ => t x)
  have ny : H.mkQ y ≠ 0 := by
    rw [ne_eq, mkQ_apply,Submodule.Quotient.mk_eq_zero];exact hy
  obtain ⟨x,nx,⟨a,ax,ann⟩,p⟩ := cyclic_piece h d ny
  obtain ⟨w,hw⟩ := H.mkQ_surjective x
  obtain ⟨b,hb,ab⟩ := hd a w (by rwa [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,
    map_smul,hw])
  let z := w-b
  have q : H.mkQ z = x := by
    have e : H.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
    unfold z;rw [map_sub,hw,e,sub_zero]
  refine ⟨z,fun hz => nx (by rw [← q];exact (Submodule.Quotient.mk_eq_zero _).mpr hz),?_,?_⟩
  · intro r hr
    obtain ⟨s,hs⟩ := ann r (by
      rwa [← q,← map_smul,mkQ_apply,Submodule.Quotient.mk_eq_zero])
    rw [hs,mul_comm,mul_smul]
    unfold z;rw [smul_sub,ab,sub_self,smul_zero]
  intro r u hu
  obtain ⟨l,hl,k,hk,e⟩ := Submodule.mem_sup.mp hu
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp hk
  have lk : H.mkQ l = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hl
  have rel : r • H.mkQ u = s • x := by
    rw [← map_smul,←e,map_add,lk,zero_add,map_smul,q]
  obtain ⟨t,ht⟩ := p r s _ rel
  have aux : r • (u-t • z) ∈ H := by
    rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply,map_smul,map_sub,map_smul,q,smul_sub,
      rel,ht,sub_self]
  obtain ⟨v,hv,ev⟩ := hd _ _ aux
  exact ⟨v+t • z,Submodule.mem_sup.mpr ⟨v,hv,_,mem_span_singleton.mpr ⟨t,rfl⟩,rfl⟩,
    by rw [smul_add,ev,smul_sub,sub_add_cancel]⟩

end
end LayerCriterion
