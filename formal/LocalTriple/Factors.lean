import LocalTriple.Density
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-! # Permuting subgroups suffice for positive triangle density -/
namespace LocalTriple
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

lemma factors_of_mul {Y P : Subgroup G} (h : (P : Set G) * Y ⊆ (Y : Set G) * P) :
    Factors Y P := by
  let S : Subgroup G :=
    { carrier := (Y : Set G) * P
      one_mem' := ⟨1,Y.one_mem,1,P.one_mem,one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨y,hy,p,hp,rfl⟩ ⟨u,hu,v,hv,rfl⟩
        obtain ⟨w,hw,t,ht,he⟩ := h ⟨p,hp,u,hu,rfl⟩
        refine ⟨y*w,Y.mul_mem hy hw,t*v,P.mul_mem ht hv,?_⟩
        change w*t = p*u at he
        change y*w*(t*v) = y*p*(u*v)
        rw [mul_assoc,←mul_assoc w,he];group
      inv_mem' := by
        rintro _ ⟨y,hy,p,hp,rfl⟩
        exact h ⟨p⁻¹,P.inv_mem hp,y⁻¹,Y.inv_mem hy,(mul_inv_rev y p).symm⟩ }
  have le : Y ⊔ P ≤ S := by
    exact sup_le (fun y hy => ⟨y,hy,1,P.one_mem,mul_one y⟩)
      (fun p hp => ⟨1,Y.one_mem,p,hp,one_mul p⟩)
  intro g hg
  obtain ⟨y,hy,p,hp,rfl⟩ := le hg
  exact ⟨⟨y,hy⟩,⟨p⁻¹,P.inv_mem hp⟩,by simp⟩

lemma factors_of_abelian {A Y P : Subgroup G} (hy : Y ≤ A) (hp : P ≤ A)
    (ab : ∀ a ∈ A, ∀ b ∈ A, a*b = b*a) : Factors Y P := by
  apply factors_of_mul
  rintro _ ⟨p,hp',y,hy',rfl⟩
  exact ⟨y,hy',p,hp',ab y (hy hy') p (hp hp')⟩

end LocalTriple
