import BilinearTails.Boxes

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable [FiniteDimensional K V] [FiniteDimensional K X]

omit [FiniteDimensional K X] in
lemma peak_restrict (A : Rect K V X) :
    ∃ C ∈ A, ∃ D : Submodule K V,
      finrank K D = finrank K (LinearMap.range C) ∧
      ∀ B ∈ A ⊓ LinearMap.ker (restrictRows D), ∀ x, B x ∈ LinearMap.range C := by
  let f (B : A) := finrank K (LinearMap.range B.val)
  have h : Set.range f ⊆ Set.Iic (finrank K V) := by
    rintro _ ⟨B,rfl⟩
    exact LinearMap.finrank_range_le _
  obtain ⟨_,⟨C,rfl⟩,hm⟩ := (Set.finite_Iic _ |>.subset h).exists_maximal
    (Set.range_nonempty f)
  obtain ⟨D,hD⟩ := (LinearMap.ker C.val).exists_isCompl
  refine ⟨C.val,C.2,D,?_,?_⟩
  · have h1 := C.val.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker C.val) D
    rw [hD.sup_eq_top,hD.inf_eq_bot,finrank_top,finrank_bot] at h2
    omega
  intro B hB x
  have incl : LinearMap.range C.val ≤ LinearMap.range (C.val + B) := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
      (show y ∈ LinearMap.ker C.val ⊔ D by rw [hD.sup_eq_top];trivial)
    have hB' : B v = 0 := DFunLike.congr_fun
      (show restrictRows D B = 0 from hB.2) (⟨v,hv⟩ : D)
    exact ⟨v,by rw [LinearMap.add_apply,hB',add_zero,map_add,show C.val u = 0 from hu,zero_add]⟩
  have hi := Submodule.finrank_mono incl
  have hr : f (⟨C.val+B,A.add_mem C.2 hB.1⟩ : A) ∈ Set.range f := ⟨_,rfl⟩
  have he := Submodule.eq_of_le_of_finrank_eq incl (le_antisymm hi (hm hr hi))
  have hx : (C.val+B) x ∈ LinearMap.range C.val := he.symm ▸ ⟨x,rfl⟩
  have hz := Submodule.sub_mem _ hx (show C.val x ∈ LinearMap.range C.val from ⟨x,rfl⟩)
  simpa only [LinearMap.add_apply,add_sub_cancel_left] using hz

/-- A rectangular matrix family of rank at most h, with common
row and column support T and Z, uses at most h (dim T + dim Z)
parameters. No assumption on field size is required. -/
theorem rectangle (A : Rect K V X) (T : Submodule K (Dual K V)) (Z : Submodule K X)
    (hout : ∀ B ∈ A, ∀ x, B x ∈ Z)
    (hin : ∀ B ∈ A, (LinearMap.ker B).dualAnnihilator ≤ T) :
    ∃ C ∈ A, finrank K A ≤ finrank K (LinearMap.range C) *
      (finrank K Z + finrank K T) := by
  obtain ⟨C,hC,D,hD,hv⟩ := peak_restrict A
  have hx := FactorialThreshold.image_cost (K:=K) (V:=V →ₗ[K] X) (W:=D →ₗ[K] X)
    (restrictRows D) A
  have hl := rows_budget A D Z hout
  rw [hD] at hl
  have hq := dual_budget _ T _ hv (fun B hB => hin B hB.1)
  rw [mul_comm] at hq
  refine ⟨C,hC,?_⟩
  rw [← hx,mul_add]
  exact Nat.add_le_add hl hq

end BilinearTails
end
