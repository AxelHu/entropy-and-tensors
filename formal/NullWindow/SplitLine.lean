import NullWindow.Slice

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {s t : Finset (Submodule K V)} {A H T : Submodule K V}

lemma split_line (ha : A ≤ T) {x : V} (hx : x ∈ T) (hn : x ∉ A) :
    ∃ B, A ≤ B ∧ x ∉ B ∧ axis B x = T := by
  let q := A.mkQ
  let U := Submodule.span K ({q x} : Set (V ⧸ A))
  obtain ⟨D,hD⟩ := U.exists_isCompl
  let B := T ⊓ D.comap q
  refine ⟨B, le_inf ha (fun y hy => ?_),fun h => ?_,?_⟩
  · change q y ∈ D
    rw [show q y = 0 from (Submodule.Quotient.mk_eq_zero A).mpr hy]
    exact D.zero_mem
  · have hx' : q x ∈ U ⊓ D :=
      ⟨Submodule.subset_span (Set.mem_singleton _),h.2⟩
    rw [hD.inf_eq_bot, Submodule.mem_bot] at hx'
    exact hn ((Submodule.Quotient.mk_eq_zero A).mp hx')
  refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem ..).mpr hx)) ?_
  intro y hy
  have hmem : q y ∈ U ⊔ D := hD.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  apply Submodule.mem_sup.mpr
  refine ⟨y-a • x,⟨T.sub_mem hy (T.smul_mem a hx),?_⟩,a • x,
    Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel ..⟩
  change q (y-a • x) ∈ D
  rw [map_sub,map_smul,←he,add_sub_cancel_left]
  exact hw


end NullWindow
end
