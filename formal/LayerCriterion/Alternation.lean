import LayerCriterion.Coordinate

/-! Alternating the components of a splitting detects a primitive vector,
including in characteristic two. -/
namespace LayerCriterion.Profile
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable (U : Submodule R (R × R))

open PiTensorProduct Jordan in
lemma alt (T : MultilinearMap R (fun _ : Bool => R × R) (M U))
    (l : T ∈ Slot _ (p U) false) (r : T ∈ Slot _ (p U) true) :
    ∃ z : R × R, U.mkQ z = T (pair (1,0) (0,1)) - T (pair (0,1) (1,0)) ∧ Hits U z := by
  obtain ⟨z,hz⟩ := U.mkQ_surjective (T (pair (1,0) (0,1)) - T (pair (0,1) (1,0)))
  refine ⟨z,hz,?_⟩
  rintro ⟨a,b⟩ h
  have e (x : R × R) : lift T (row (a,b) x) = lift T (row x (a,b)) := by
    rw [row,row,lift.tprod,lift.tprod,l _ ((Submodule.Quotient.mk_eq_zero _).mpr h),
      r _ ((Submodule.Quotient.mk_eq_zero _).mpr h)]
  have first := e (0,1)
  have second := e (1,0)
  rw [(expand a b _).1,(expand a b _).2] at first second
  simp only [row,map_add,map_smul,lift.tprod,add_left_cancel_iff,add_right_cancel_iff] at first second
  constructor
  · rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,map_smul,hz,smul_sub,sub_eq_zero]
    exact first
  · rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,map_smul,hz,smul_sub,sub_eq_zero]
    exact second.symm

variable (k : ∀ u ∈ U, u.1 ∈ m ∧ u.2 ∈ m)

lemma both (Y X : Form m U k) (hy : Y ∈ Slot _ (p U) true)
    (hx : X ∈ Slot _ (p U) false) (e : Y + X = test m U k) :
    ((C m U k).compMultilinearMap Y ∈ Slot _ (p U) false) ∧
    ((D m U k).compMultilinearMap X ∈ Slot _ (p U) true) := by
  constructor
  · intro x h
    have t := left m U k x h
    rw [← e,LinearMap.compMultilinearMap_apply,MultilinearMap.add_apply,hx x h,add_zero] at t
    exact t
  · intro x h
    have t := right m U k x h
    rw [← e,LinearMap.compMultilinearMap_apply,MultilinearMap.add_apply,hy x h,zero_add] at t
    exact t

include k in
open Jordan in
lemma primitive_of_image (h : SplitImage (p U)) (hm : m.IsPrime) :
    ∃ x : R × R, (x.1 ∉ m ∨ x.2 ∉ m) ∧ Hits U x := by
  have t := slices_if_image _ h (kills m U k)
  rw [Slices,iSup_bool_eq,Submodule.mem_sup] at t
  obtain ⟨Y,hy,X,hx,e⟩ := t
  obtain ⟨l,r⟩ := both U k Y X hy hx e
  obtain ⟨a,ha,ca⟩ := alt U _ l (by
    intro x hx
    rw [LinearMap.compMultilinearMap_apply,hy x hx,map_zero])
  obtain ⟨b,hb,cb⟩ := alt U _ (by
    intro x hh
    rw [LinearMap.compMultilinearMap_apply,hx x hh,map_zero]) r
  by_cases n : a.1 ∈ m
  · refine ⟨b,Or.inr ?_,cb⟩
    intro n'
    have z (x) : f m U k (C m U k (Y x)) + g m U k (D m U k (X x)) =
        m.mkQ ((x false).1 * (x true).2) := by
      rw [show g m U k (D m U k (X x)) = f m U k (C m U k (X x)) from (X x).property.symm,
        ← map_add,← map_add,← MultilinearMap.add_apply,e]
      change f m U k ((x true).2 • U.mkQ (x false)) = _
      rw [map_smul,mul_comm,← smul_eq_mul, map_smul]
      rfl
    have e' : f m U k (U.mkQ a) + g m U k (U.mkQ b) = m.mkQ 1 := by
      rw [ha,hb,map_sub,map_sub,sub_add_sub_comm]
      simp only [LinearMap.compMultilinearMap_apply,z,pair,if_false,if_true,Bool.false_eq_true,
        mul_one,mul_zero,map_zero,sub_zero]
    have p' : m.mkQ a.1 + m.mkQ b.2 = m.mkQ 1 := e'
    rw [mkQ_apply,mkQ_apply,mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr n,
      (Submodule.Quotient.mk_eq_zero _).mpr n',zero_add] at p'
    exact hm.one_notMem ((Submodule.Quotient.mk_eq_zero _).mp p'.symm)
  exact ⟨a,Or.inl n,ca⟩

lemma resolves_of_image (hm : m.IsPrime)
    (h : ∀ U : Submodule R (R × R), SplitImage (p U)) : Resolves m := by
  intro V
  by_cases k : ∀ u ∈ V, u.1 ∈ m ∧ u.2 ∈ m
  · exact primitive_of_image V k (h V) hm
  push Not at k
  obtain ⟨x,hx,n⟩ := k
  exact ⟨x,by tauto,fun u _ => ⟨V.smul_mem _ hx,V.smul_mem _ hx⟩⟩

end
end LayerCriterion.Profile
