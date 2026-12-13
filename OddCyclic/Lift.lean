import OddCyclic.Fibers
import Mathlib.Tactic.Group

/-! # Comparing differences of two lifts -/
namespace OddCyclic
open Subgroup
noncomputable section
variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
local notation "π" => QuotientGroup.mk' N

def Rep (A B : Subgroup G) (x : G ⧸ N) (w : N) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, π a=x ∧ π b=x ∧ w.val=a*b⁻¹

lemma kernel {a b : G} (e : π a = π b) : a*b⁻¹ ∈ N := by
  rw [←div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.mp e

lemma mkRep {A B : Subgroup G} {x : G ⧸ N} {a b : G}
    (ha : a ∈ A) (hb : b ∈ B) (e : π a = x) (d : π b = x) :
    ∃ w, Rep N A B x w ∧ w.val=a*b⁻¹ :=
  ⟨⟨a*b⁻¹,kernel N (e.trans d.symm)⟩,⟨a,ha,b,hb,e,d,rfl⟩,rfl⟩

lemma repOf {A B : Subgroup G} {x : G ⧸ N} (h : x ∈ over N A) (k : x ∈ over N B) :
    ∃ w, Rep N A B x w := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,d⟩ := k
  obtain ⟨w,r,_⟩ := mkRep N ha hb e d
  exact ⟨w,r⟩

lemma repOfInter {A B : Subgroup G} {x : G ⧸ N} (h : x ∈ over N (A ⊓ B)) :
    Rep N A B x 1 := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha.1,a,ha.2,e,e,(mul_inv_cancel a).symm⟩

lemma repRight {A B : Subgroup G} {x y : G ⧸ N} {w : N}
    (r : Rep N A B x w) (hy : y ∈ over N (A ⊓ B)) : Rep N A B (x*y) w := by
  obtain ⟨a,ha,b,hb,e,d,j⟩ := r
  obtain ⟨c,hc,t⟩ := hy
  exact ⟨a*c,A.mul_mem ha hc.1,b*c,B.mul_mem hb hc.2,by rw [map_mul,e,t],
    by rw [map_mul,d,t],by rw [j]; group⟩

variable [IsMulCommutative N] {A B : Subgroup G} {x y : G ⧸ N} {u v : N}

def span (A B : Subgroup G) := under N A ⊔ under N B

lemma compareReps (h : Rep N A B x u) (k : Rep N A B x v) :
    u/v ∈ span N A B := by
  obtain ⟨a,ha,b,hb,e,d,j⟩ := h
  obtain ⟨a',ha',b',hb',e',d',j'⟩ := k
  let p : N := ⟨a*a'⁻¹,kernel N (e.trans e'.symm)⟩
  let q : N := ⟨b*b'⁻¹,kernel N (d.trans d'.symm)⟩
  have w : u=p*v*q⁻¹ := by
    apply Subtype.ext
    change u.val=a*a'⁻¹*v.val*(b*b'⁻¹)⁻¹
    rw [j,j']
    group
  refine mem_sup.mpr ⟨p,A.mul_mem ha (A.inv_mem ha'),q⁻¹,
    B.inv_mem (B.mul_mem hb (B.inv_mem hb')),?_⟩
  rw [w,mul_right_comm p v, mul_div_cancel_right]

lemma sameFiber (h : Rep N A B x u) (k : Rep N A B y v)
    (e : u/v ∈ span N A B) : x⁻¹*y ∈ over N (A ⊓ B) := by
  obtain ⟨a,ha,b,hb,t,d,j⟩ := h
  obtain ⟨a',ha',b',hb',t',d',j'⟩ := k
  obtain ⟨p,hp,q,hq,z⟩ := mem_sup.mp e
  have pv : p*v*q = u := by rw [mul_right_comm,z,div_mul_cancel]
  have w := congrArg Subtype.val pv
  change p.val*v.val*q.val=u.val at w
  rw [j,j'] at w
  have ex : a⁻¹*(p.val*a')=b⁻¹*(q.val⁻¹*b') := by
    calc
      _ = a⁻¹ * (p.val*(a'*b'⁻¹)*q.val) * (q.val⁻¹*b') := by group
      _ = _ := by rw [w]; group
  refine ⟨a⁻¹*(p.val*a'),⟨A.mul_mem (A.inv_mem ha) (A.mul_mem hp ha'),?_⟩,?_⟩
  · rw [ex]
    exact B.mul_mem (B.inv_mem hb) (B.mul_mem (B.inv_mem hq) hb')
  · have ep : π p.val=1 := by
      rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff];exact p.property
    rw [map_mul,map_inv,map_mul,t,t',ep,one_mul]

end
end OddCyclic
