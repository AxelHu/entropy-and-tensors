import SpectralFlags.Positive

/-! Counting simultaneous annihilators at a conductor cutoff. -/
noncomputable section
namespace SpectralFlags
open Finset
open scoped Classical
variable {C Z : Type*} [AddCommGroup C] [AddCommGroup Z]
  [Fintype C] [Fintype Z]

def silent (H : AddSubgroup C) (χ : AddChar C ℂ) : ℂ :=
  if ∀ x : H, χ x = 1 then 1 else 0

lemma silence (H : AddSubgroup C) (χ : AddChar C ℂ) :
    silent H χ * Fintype.card H = ∑ x : H, χ x := by
  have h := (χ.compAddMonoidHom H.subtype).sum_eq_ite
  have eq : χ.compAddMonoidHom H.subtype = 0 ↔ ∀ x : H, χ x = 1 := by
    constructor
    · exact fun e x => by
        change χ.compAddMonoidHom H.subtype x = 1
        rw [e,AddChar.zero_apply]
    · intro e; ext x; simpa using e x
  simpa [silent,eq,ite_mul] using h.symm

def mass (f : C →+ Z) (H : AddSubgroup C) (J : AddSubgroup Z) : ℂ :=
  ∑ ψ : AddChar Z ℂ, silent J ψ * silent H (ψ.compAddMonoidHom f)

lemma fibre (z : Z) (J : AddSubgroup Z) :
    ∑ y : J, (∑ ψ : AddChar Z ℂ, ψ (y.val + z)) =
      if z ∈ J then (Fintype.card Z : ℂ) else 0 := by
  simp_rw [AddChar.sum_apply_eq_ite,add_eq_zero_iff_eq_neg]
  by_cases hz : z ∈ J
  · rw [if_pos hz]
    let q : J := ⟨-z,J.neg_mem hz⟩
    have t (y : J) : y.val = -z ↔ y = q := ⟨fun h => Subtype.ext h,fun h => h ▸ rfl⟩
    simp [t]
  · rw [if_neg hz]
    refine sum_eq_zero fun y _ => if_neg fun h => ?_
    exact hz (neg_mem_iff.mp (h ▸ y.property : -z ∈ J))

theorem mass_formula (f : C →+ Z) (H : AddSubgroup C) (J : AddSubgroup Z) :
    mass f H J * (Fintype.card J * (Fintype.card H:ℂ)) =
      (Fintype.card Z:ℂ) * Fintype.card ↥(H ⊓ J.comap f) := by
  have e (ψ : AddChar Z ℂ) : silent J ψ * silent H (ψ.compAddMonoidHom f) *
      (Fintype.card J * (Fintype.card H:ℂ)) =
      ∑ x : H, ∑ y : J, ψ (y.val + f x) := by
    rw [mul_mul_mul_comm,silence,silence,mul_sum]
    simp_rw [sum_mul,ψ.map_add_eq_mul,AddChar.compAddMonoidHom_apply]
  unfold mass
  rw [sum_mul]
  simp_rw [e]
  rw [sum_comm]
  have eq (x : H) : ∑ ψ : AddChar Z ℂ, ∑ y : J, ψ (y.val + f x) =
      if f x ∈ J then (Fintype.card Z:ℂ) else 0 := by
    rw [sum_comm]; exact fibre _ _
  simp_rw [eq]
  let E : {x : H // f x ∈ J} ≃ ↥(H ⊓ J.comap f) :=
    { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr E,Fintype.card_subtype,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

end SpectralFlags
