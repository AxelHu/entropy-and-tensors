import OddCyclic.Lift

/-! # Transport on an abelian normal subgroup -/
namespace OddCyclic
open Subgroup
noncomputable section
variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
local notation "π" => QuotientGroup.mk' N

def turn (g : G) : N →* N := (MulAut.conjNormal g).toMonoidHom

lemma turn_under {A : Subgroup G} {a : G} {u : N} (h : a ∈ A)
    (k : u ∈ under N A) : turn N a u ∈ under N A :=
  A.mul_mem (A.mul_mem h k) (A.inv_mem h)

variable [IsMulCommutative N] {A B : Subgroup G} {x y : G ⧸ N} {u v : N}

lemma sameTurn {a b : G} (h : π a=π b) (u : N) : turn N a u=turn N b u := by
  have t : a⁻¹*b ∈ N := QuotientGroup.eq.mp h
  let d : N := ⟨a⁻¹*b,t⟩
  have k := congrArg Subtype.val (mul_comm d u)
  change a⁻¹*b*u.val=u.val*(a⁻¹*b) at k
  apply Subtype.ext
  change a*u.val*a⁻¹=b*u.val*b⁻¹
  calc
    _ = a*(u.val*(a⁻¹*b))*b⁻¹ := by group
    _ = _ := by rw [←k];group

lemma turn_span {a : G} (h : π a ∈ over N A) (k : π a ∈ over N B) (hu : u ∈ span N A B) :
    turn N a u ∈ span N A B := by
  obtain ⟨c,hc,e⟩ := h
  obtain ⟨d,hd,e'⟩ := k
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_sup.mp hu
  rw [map_mul]
  exact mem_sup.mpr ⟨turn N c s,turn_under N hc hs,turn N d t,turn_under N hd ht,
    by rw [sameTurn N e,sameTurn N e']⟩

omit [IsMulCommutative N] in
lemma repMul {a b : G} (h : a ∈ A) (k : b ∈ B) (e : π a=x) (d : π b=x)
    (j : u.val=a*b⁻¹) (r : Rep N A B y v) :
    Rep N A B (x*y) (turn N a v*u) := by
  obtain ⟨c,hc,t,ht,l,m,o⟩ := r
  refine ⟨a*c,A.mul_mem h hc,b*t,B.mul_mem k ht,by rw [map_mul,e,l],by rw [map_mul,d,m],?_⟩
  change a*v.val*a⁻¹*u.val=a*c*(b*t)⁻¹
  rw [j,o]
  group

omit [IsMulCommutative N] in
lemma repMulMem {U : Subgroup N} (h : Rep N A B x u) (k : Rep N A B y v)
    (p : u ∈ U) (r : ∀ a, π a=x → turn N a v ∈ U) :
    ∃ w ∈ U, Rep N A B (x*y) w := by
  obtain ⟨a,ha,b,hb,e,d,j⟩ := h
  exact ⟨_,U.mul_mem (r a e) p, repMul N ha hb e d j k⟩

end
end OddCyclic
