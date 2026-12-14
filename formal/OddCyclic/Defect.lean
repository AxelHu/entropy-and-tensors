import OddCyclic.Move

/-! # The defect of a common lift is an affine orbit -/
namespace OddCyclic
open Subgroup
noncomputable section
variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
local notation "π" => QuotientGroup.mk' N

def proj (A B : Subgroup G) : N →* N ⧸ span N A B :=
  QuotientGroup.mk' (span N A B)

variable {A B : Subgroup G} {L : Subgroup (G ⧸ N)}

lemma equivalent {u v : N} {x : G ⧸ N} (h : Rep N A B x u) (k : Rep N A B x v) :
    proj N A B u = proj N A B v :=
  QuotientGroup.eq_iff_div_mem.mpr (compareReps N h k)

lemma faultFibers {g : L → N} (r : ∀ x : L, Rep N A B x (g x)) :
    ∀ x y : L, proj N A B (g x)=proj N A B (g y) → (x.val)⁻¹*y.val ∈ over N (A ⊓ B) :=
  fun x y h => sameFiber N (r x) (r y) (QuotientGroup.eq_iff_div_mem.mp h)

lemma faultZero {g : L → N} (r : ∀ x : L, Rep N A B x (g x)) :
    proj N A B (g 1) = 1 := by
  have h : (1:L).val ∈ over N (A ⊓ B) := (over N _).one_mem
  exact (equivalent N (r 1) (repOfInter N h)).trans (map_one _)

lemma faultAction {g : L → N} (r : ∀ x : L, Rep N A B x (g x)) (x : L) :
    ∃ a : (N ⧸ span N A B) →* (N ⧸ span N A B), ∀ y : L,
      proj N A B (g (x*y)) = proj N A B (g x) * a (proj N A B (g y)) := by
  obtain ⟨a,h,b,k,e,d,j⟩ := r x
  let t := (proj N A B).comp (turn N a)
  have le : span N A B ≤ t.ker := by
    intro u hu
    change (↑(turn N a u) : N ⧸ span N A B)=1
    rw [QuotientGroup.eq_one_iff]
    exact turn_span N ⟨a,h,rfl⟩ ⟨b,k,d.trans e.symm⟩ hu
  refine ⟨QuotientGroup.lift _ t le, fun y => ?_⟩
  have eq : proj N A B (g (x*y)) = proj N A B (turn N a (g y) * g x) :=
    equivalent N (r (x*y)) (repMul N h k e d j (r y))
  rw [eq,map_mul,mul_comm]
  rfl

end
end OddCyclic
