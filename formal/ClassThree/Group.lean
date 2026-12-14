import ClassThree.Count
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group
open Subgroup
open scoped commutatorElement
/-! # Elementary class-three identities -/
namespace ClassThree
open QuotientGroup
variable {G : Type*} [Group G]

abbrev second (G : Type*) [Group G] := upperCentralSeries G 2

theorem second_iff {x : G} :
    x ∈ second G ↔ ∀ y : G, ⁅x,y⁆ ∈ center G := by
  rw [second,mem_upperCentralSeries_succ_iff,upperCentralSeries_one]
  exact Iff.rfl

class Low (G : Type*) [Group G] : Prop where
  low (x y : G) : ⁅x,y⁆ ∈ second G
export Low (low)

theorem low_iff : Low G ↔ upperCentralSeries G 3 = ⊤ := by
  constructor
  · intro h
    apply top_unique
    exact fun x _ => mem_upperCentralSeries_succ_iff.mpr (h.low x)
  · intro h
    exact ⟨fun x => mem_upperCentralSeries_succ_iff.mp
      (show x ∈ upperCentralSeries G 3 from h.symm ▸ mem_top _)⟩

theorem toCenter {a : G} (h : a ∈ center G) (x : G) : Commute a x :=
  (mem_center_iff.mp h x).symm

theorem flip (x y : G) : ⁅y,x⁆ = ⁅x,y⁆⁻¹ := (commutatorElement_inv x y).symm

theorem mulComm {A : Subgroup G} {x y : G} (hx : x ∈ A) (hy : y ∈ A) : ⁅x,y⁆ ∈ A :=
  A.mul_mem (A.mul_mem (A.mul_mem hx hy) (A.inv_mem hx)) (A.inv_mem hy)

theorem cpair {a b c : G} (h : ⁅a,c⁆ ∈ center G) :
    ⁅a,b*c⁆ = ⁅a,b⁆ * ⁅a,c⁆ := by
  rw [show ⁅a,b*c⁆ = ⁅a,b⁆ * (b * ⁅a,c⁆ * b⁻¹) by simp only [commutatorElement_def]; group]
  rw [(toCenter h b).symm.eq,mul_inv_cancel_right]

theorem cpair' {a b c : G} (k : ⁅b,c⁆ ∈ center G) :
    ⁅a*b,c⁆ = ⁅a,c⁆ * ⁅b,c⁆ := by
  rw [flip c (a*b),cpair (show ⁅c,b⁆ ∈ center G from
    commutatorElement_inv b c ▸ (center G).inv_mem k),
    mul_inv_rev,commutatorElement_inv,commutatorElement_inv,(toCenter k _).eq]

def cms (a : G) (h : a ∈ second G) : G →* G :=
  MonoidHom.mk' (fun y => ⁅a,y⁆) (fun _ z => cpair (second_iff.mp h z))

theorem gone {a : G} (h : a ∈ second G) {x : G} (hx : x ∈ commutator G) : Commute a x := by
  have e : commutator G ≤ (cms a h).ker := by
    apply commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact toCenter (second_iff.mp h x) _
  exact commutatorElement_eq_one_iff_commute.mp (MonoidHom.mem_ker.mp (e hx))

def plane (A : Subgroup G) := A ⊔ second G

theorem base (A : Subgroup G) : A ≤ plane A := le_sup_left

theorem sec (A : Subgroup G) : second G ≤ plane A := le_sup_right

instance (A : Subgroup G) [Low G] : (plane A).Normal where
  conj_mem x hx y := by
    rw [show y*x*y⁻¹ = ⁅y,x⁆ * x by rw [commutatorElement_def]; group]
    exact (plane A).mul_mem (sec _ (low y x)) hx

instance (A : Subgroup G) [Low G] : CommGroup (G ⧸ plane A) where
  mul_comm := by
    intro a b
    obtain ⟨x,rfl⟩ := mk'_surjective (plane A) a
    obtain ⟨y,rfl⟩ := mk'_surjective (plane A) b
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (sec _ (low _ _))

end ClassThree
