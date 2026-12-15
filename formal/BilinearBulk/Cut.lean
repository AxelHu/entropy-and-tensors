import BilinearTails.NearFree
import BilinearExplosion.AltCap

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [FiniteDimensional K V] [FiniteDimensional K X]

/-- Dimension of the family of maps supported on one rectangle. -/
lemma cut (A : Rect K V X) (D : Submodule K V) (Z : Submodule K X)
    (hout : ∀ B ∈ A, ∀ x, B x ∈ Z)
    (hz : ∀ B ∈ A, ∀ x ∈ D, B x = 0) :
    finrank K A ≤ (finrank K V - finrank K D)*finrank K Z := by
  obtain ⟨E,h⟩ := D.exists_isCompl
  have he : finrank K V - finrank K D = finrank K E := by
    rw [← Submodule.finrank_add_eq_of_isCompl h]; omega
  rw [he]
  apply inject_budget A E Z hout
  intro B hB hy
  ext x
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ D ⊔ E by rw [h.sup_eq_top];trivial)
  rw [map_add,hz B hB u hu,hy v hv,add_zero]
  rfl

omit [FiniteDimensional K V] in
lemma in_radical {B : Bi K V} {U : Submodule K (Dual K V)}
    (ha : ZeroDiag B) (hr : ∀ x, B x ∈ U) {y : V} (hy : y ∈ U.dualCoannihilator) :
    B y = 0 := by
  apply LinearMap.ext
  intro x
  rw [skew ha,(Submodule.mem_dualCoannihilator y).mp hy _ (hr x), neg_zero]
  rfl

lemma support_cap (A : Submodule K (Bi K V)) (U : Submodule K (Dual K V))
    (ha : ∀ B ∈ A, ZeroDiag B) (hr : ∀ B ∈ A, ∀ x, B x ∈ U) :
    2*finrank K A + finrank K U ≤ finrank K U * finrank K U := by
  obtain ⟨E,h⟩ := U.dualCoannihilator.exists_isCompl
  have he : finrank K E = finrank K U := by
    have h₁ := Submodule.finrank_add_eq_of_isCompl h
    have h₂ := Subspace.finrank_add_finrank_dualCoannihilator_eq U
    omega
  have h₃ : A ⊓ LinearMap.ker (pull E.subtype) = ⊥ := by
    apply eq_bot_iff.mpr
    intro B hb
    change B = 0
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have top (z : V) : z ∈ U.dualCoannihilator ⊔ E := by rw [h.sup_eq_top];trivial
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (top x)
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp (top y)
    have hx := DFunLike.congr_fun (DFunLike.congr_fun
       (show pull E.subtype B = 0 from hb.2) ⟨v,hv⟩) ⟨t,ht⟩
    rw [map_add B,in_radical (ha B hb.1) (hr B hb.1) hu,zero_add,map_add,
      (Submodule.mem_dualCoannihilator s).mp hs _ (hr B hb.1 v),zero_add]
    exact hx
  have h₄ := FactorialThreshold.image_cost (K:=K) (V:=Bi K V) (W:=Bi K E) (pull E.subtype) A
  rw [h₃,finrank_bot,add_zero] at h₄
  have h₅ := alt_cap (A.map (pull E.subtype)) (by
    rintro _ ⟨B,hB,rfl⟩ x;exact ha B hB x)
  rwa [h₄,he] at h₅


end BilinearBulk
end
