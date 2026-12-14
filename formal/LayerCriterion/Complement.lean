import LayerCriterion.Relative
import Mathlib.Order.Zorn
import Mathlib.LinearAlgebra.Projection

/-! A splitting argument for relative divisibility, without invoking
the classification of modules over Artinian principal ideal rings. -/
namespace LayerCriterion
open Submodule Chase
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem complement (h : Arithmetic R) (d : Stops R) {D : Submodule R M} (p : RelDiv D) :
    ∃ K, IsCompl D K := by
  classical
  let A := {K : Submodule R M | Disjoint D K ∧ RelDiv (D ⊔ K)}
  have chain (s : Set (Submodule R M)) (hs : s ⊆ A) (c : IsChain (· ≤ ·) s)
      (i) (hi : i ∈ s) : ∃ ub ∈ A, ∀ L ∈ s, L ≤ ub := by
    refine ⟨sSup s,⟨?_,?_⟩,fun _ hL => le_sSup hL⟩
    · apply Submodule.disjoint_def.mpr
      intro x hx hxs
      obtain ⟨K,hK,xk⟩ := (Submodule.mem_sSup_of_directed ⟨i,hi⟩ c.directedOn).mp hxs
      exact Submodule.disjoint_def.mp (hs hK).1 _ hx xk
    · intro r x e
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp e
      obtain ⟨K,hK,vk⟩ := (Submodule.mem_sSup_of_directed ⟨i,hi⟩ c.directedOn).mp hv
      obtain ⟨y,hy,t⟩ := (hs hK).2 r x (Submodule.mem_sup.mpr ⟨u,hu,v,vk,eq⟩)
      exact ⟨y,(sup_le_sup_left (le_sSup hK) D) hy,t⟩
  have init : (⊥ : Submodule R M) ∈ A := ⟨disjoint_bot_right,by simpa using p⟩
  obtain ⟨K,_,mk⟩ := zorn_le_nonempty₀ A chain ⊥ init
  have kd := (show K ∈ A from mk.1)
  refine ⟨K,kd.1,codisjoint_iff.mpr ?_⟩
  by_contra ne
  obtain ⟨z,nz,hz,rd⟩ := enlarge h d kd.2 ne
  have plus : K ⊔ R ∙ z ∈ A := by
    refine ⟨Submodule.disjoint_def.mpr ?_, by rwa [←sup_assoc]⟩
    intro x hx xk
    obtain ⟨k,hk,v,hv,e⟩ := Submodule.mem_sup.mp xk
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
    have a : r • z ∈ D ⊔ K := by
      refine Submodule.mem_sup.mpr ⟨x,hx,-k,K.neg_mem hk,?_⟩
      rw [←e];abel
    rw [hz r a,add_zero] at e
    exact Submodule.disjoint_def.mp kd.1 x hx (e ▸ hk)
  exact nz ((le_sup_right : K ≤ D ⊔ K)
    (mk.2 plus le_sup_left ((le_sup_right : R ∙ z ≤ K ⊔ R ∙ z) (mem_span_singleton_self z))))

#print axioms complement

end
end LayerCriterion
