import CountableCorner.Stalk
import LayerCriterion.Relative

/-! Work over the original ring throughout: localization at a maximal
ideal is a quotient once powers stabilize. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion
variable {A : Type u} [AddCommGroup A] [Module R A] {m : Ideal R} {p : R}

structure Axis (m : Ideal R) (p : R) : Prop where
  prime : m.IsPrime
  powers : RegularPowers R
  chain : ChainAt m
  small : p ∈ m
  covers : ∀ r ∈ m, Div m p r

def thin (m : Ideal R) (A : Type u) [AddCommGroup A] [Module R A] :=
  ∀ a, GermZero m a → ∀ x : A, a • x = 0

def vanished (m : Ideal R) (hm : m.IsPrime) (A : Type u) [AddCommGroup A] [Module R A] :
    Submodule R A where
  carrier := {x | ∃ s ∉ m, s • x = 0}
  zero_mem' := ⟨1,hm.one_notMem,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨s,ns,g⟩ ⟨t,nt,w⟩
    exact ⟨s*t,hm.mul_notMem ns nt,by
      rw [smul_add,mul_comm s t,mul_smul,g,smul_zero,mul_comm,mul_smul,w,smul_zero,zero_add]⟩
  smul_mem' := by
    rintro r y ⟨s,ns,g⟩
    exact ⟨s,ns,by rw [smul_comm,g,smul_zero]⟩

lemma thin_germ (m : Ideal R) (hm : m.IsPrime) (A : Type u) [AddCommGroup A] [Module R A] :
    thin m (A ⧸ vanished m hm A) := by
  rintro a ⟨s,u,h⟩ y
  let S := vanished m hm A
  obtain ⟨x,rfl⟩ := S.mkQ_surjective y
  rw [←map_smul,mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨s,u,by rw [←mul_smul,h,zero_smul]⟩

lemma thin.quotient (h : thin m A) (D : Submodule R A) : thin m (A ⧸ D) := by
  intro a ha y
  obtain ⟨x,rfl⟩ := D.mkQ_surjective y
  rw [←map_smul,h _ ha,map_zero]

lemma thin.off (h : thin m A) {b : R} (u : Off m b) (x : A) : b • x = x := by
  have t := h (b-1) ⟨b,u.1,by rw [mul_sub,mul_one,u.2,sub_self]⟩ x
  rwa [sub_smul,one_smul,sub_eq_zero] at t

lemma thin.scalar (h : thin m A) (d : RegularPowers R) (hm : m.IsPrime) {a b : R}
    (l : Div m a b) : ∃ t : R, ∀ x : A, b • x = a • t • x := by
  obtain ⟨e,u,t,ht⟩ := patch_dvd d hm l
  exact ⟨t,fun x => by rw [←mul_smul,←ht,mul_comm,mul_smul,h.off u]⟩

lemma compare_powers (prime : m.IsPrime) (covers : ∀ s ∈ m, Div m p s) (r : R) (n : ℕ) : Div m (p^(n+1)) r ∨ Div m r (p^n) := by
  by_cases t : r ∈ m
  · induction n generalizing r with
    | zero => simpa using Or.inl (covers r t)
    | succ n ih =>
      obtain ⟨s,u,b,hb⟩ := covers r t
      by_cases v : b ∈ m
      · rcases ih b v with ⟨z,nz,c,hc⟩|⟨z,nz,c,hc⟩
        · exact .inl ⟨z*s,prime.mul_notMem nz u,c,by
            rw [mul_assoc,hb,mul_left_comm,hc,pow_succ' p (n+1),mul_assoc]⟩
        exact .inr ⟨z,nz,s*c,by rw [pow_succ',mul_left_comm,hc,←mul_assoc,←hb];ring⟩
      exact .inr ⟨b,v,s*p^n,by rw [pow_succ',←mul_assoc,mul_comm b p,←hb];ring⟩
  exact .inr ⟨r,t,dvd_mul_right _ _⟩

namespace Axis
variable (h : Axis m p)
include h


lemma either (r : R) (n : ℕ) : Div m (p^(n+1)) r ∨ Div m r (p^n) :=
  compare_powers h.prime h.covers r n

lemma small_factor {r s : R} (k : ¬ Div m r s) :
    ∃ b ∈ m, ∃ e, Off m e ∧ e * r = s * b := by
  obtain ⟨e,u,b,hb⟩ := patch_dvd h.powers h.prime
    (show Div m s r from (h.chain r s).resolve_left k)
  exact ⟨b,by by_contra n;exact k ⟨b,n,e,by rw [mul_comm b s,←hb,mul_comm]⟩,e,u,hb⟩

end Axis
end
end CountableCorner
