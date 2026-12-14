import LocalTriple.Main
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card

/-! # The chart in the left coset space of the fourth entry -/
namespace LocalTriple
open Subgroup ClassThree
noncomputable section
variable {G : Type*} [Group G]

def foot (H D : Subgroup G) : Set (G ⧸ D) :=
  (QuotientGroup.mk : G → G ⧸ D) '' (H : Set G)

lemma foot_mono {H K : Subgroup G} (h : H ≤ K) (D : Subgroup G) :
    foot H D ⊆ foot K D := Set.image_mono h

lemma origin (H D : Subgroup G) : (QuotientGroup.mk 1 : G ⧸ D) ∈ foot H D :=
  ⟨1,H.one_mem,rfl⟩

lemma foot_mem {H D : Subgroup G} {f : G} (hf : f ∈ H) {x : G ⧸ D} :
    f • x ∈ foot H D ↔ x ∈ foot H D := by
  have hl (g : G) (hg : g ∈ H) {v : G ⧸ D} : v ∈ foot H D → g • v ∈ foot H D := by
    rintro ⟨a,ha,rfl⟩
    exact ⟨g*a,H.mul_mem hg ha,rfl⟩
  exact ⟨fun h => by simpa using hl _ (H.inv_mem hf) h,hl _ hf⟩

lemma foot_index (H D : Subgroup G) : (foot H D).ncard = D.relIndex H := by
  let o := (QuotientGroup.mk (1:G) : G ⧸ D)
  have e (x : H) : x • o = (QuotientGroup.mk x.val : G ⧸ D) := by
    change (QuotientGroup.mk (x.val * 1) : G ⧸ D) = _
    rw [mul_one]
  have orb : foot H D = MulAction.orbit H o := by
    ext x
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨g,hg⟩,e _⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g.val,g.property,(e _).symm⟩
  have stab : MulAction.stabilizer H o = D.subgroupOf H := by
    ext x
    rw [MulAction.mem_stabilizer_iff,e,eq_comm]
    change (QuotientGroup.mk 1 : G ⧸ D) = QuotientGroup.mk x.val ↔ x.val ∈ D
    rw [QuotientGroup.eq,inv_one,one_mul]
  rw [orb,←Nat.card_coe_set_eq,Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H o),
    stab]
  rfl

lemma footprint (H D : Subgroup G) :
    (foot H D).ncard * Nat.card (H ⊓ D : Subgroup G) = Nat.card H := by
  rw [foot_index,inf_comm H,←within]
  exact (D.subgroupOf H).index_mul_card

end
end LocalTriple
