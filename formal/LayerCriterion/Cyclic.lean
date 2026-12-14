import LayerCriterion.Longest
import Mathlib.Tactic.LinearCombination

/-! A nonzero cyclic piece, relatively divisible and with principal annihilator. -/
namespace LayerCriterion
open Submodule Chase
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]

lemma cyclic_piece (h : Arithmetic R) (d : Stops R) {y : M} (hy : y ≠ 0) :
    ∃ x : M, x ≠ 0 ∧ (∃ a : R, a • x = 0 ∧ ∀ r : R, r • x = 0 → a ∣ r) ∧
      ∀ (r s : R) (w : M), r • w = s • x → ∃ t : R, s • x = r • t • x := by
  obtain ⟨m,hm,c,cy⟩ := pick d hy
  obtain ⟨p,hp,gp⟩ := c.parameter (h m hm) hm.isPrime d
  obtain ⟨n,z,x,ex,px⟩ := Component.longest hm.isPrime d hp cy
  refine ⟨x,fun e => px (by rw [e,smul_zero]),?_,?_⟩
  · refine ⟨(1-c.e)+c.e*p^(n+1),?_,?_⟩
    · rw [add_smul,sub_smul,one_smul,ex,sub_self,zero_add,mul_comm,mul_smul,z]
    intro r e
    obtain ⟨v,hv⟩ := Component.top_order gp ex px r e
    refine ⟨(1-c.e)*r+c.e*v,?_⟩
    have t : c.e*c.e=c.e := c.idem
    linear_combination (c.e) * hv + (p^(n+1)*r-2*r-p^(n+1)*v+v) * t
  intro r s w eq
  by_cases k : r ∣ c.e*s
  · obtain ⟨t,ht⟩ := k
    exact ⟨t,by rw [←mul_smul,←ht,mul_comm,mul_smul,ex]⟩
  obtain ⟨b,hb,er⟩ := c.smaller (h m hm) k
  let u := x - (c.e*b) • w
  have eu : c.e • u = u := by
    unfold u;rw [smul_sub,ex,←mul_smul,←mul_assoc,c.idem]
  have pu : p^n • u ≠ 0 := by
    obtain ⟨t,ht⟩ := gp b hb
    have a : p^n*(c.e*b) = t*(p^(n+1)*c.e) := by
      calc
        _ = p^n*(c.e*(c.e*b)) := by rw [←mul_assoc c.e,c.idem]
        _ = _ := by rw [ht,pow_succ];ring
    unfold u;rw [smul_sub,←mul_smul,a,mul_smul,mul_smul,z,smul_zero,sub_zero]
    exact px
  have su : s • u = 0 := by
    have a : s*(c.e*b) = c.e*r := by
      calc
        _ = c.e*(s*b) := by ring
        _ = _ := by rw [←er,←mul_assoc,c.idem]
    unfold u;rw [smul_sub,←mul_smul,a,mul_smul,eq,smul_comm c.e s,ex,sub_self]
  have sx := Component.killed z ex s (Component.top_order gp eu pu s su)
  exact ⟨0,by rw [sx,zero_smul,smul_zero]⟩

end
end LayerCriterion
