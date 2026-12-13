import OddCyclic.Defect
import OddCyclic.Cocycle

/-! # Two counting comparisons for projected intersections -/
namespace OddCyclic
open Subgroup ClassThree
noncomputable section
variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

def via (A B : Subgroup G) (U : Subgroup N) (x : G ⧸ N) : Prop :=
  ∃ w ∈ U, Rep N A B x w

theorem direct {A B : Subgroup G} {L : Subgroup (G ⧸ N)} {U : Subgroup N}
    (le : span N A B ≤ U) (h : ∀ x ∈ L, via N A B U x) :
    wt L - wt (over N (A ⊓ B)) ≤ wt U - wt (span N A B) := by
  choose g hg r using (fun x : L => h x x.property)
  let f : L → N ⧸ span N A B := fun x => proj N A B (g x)
  refine rangeBound f le (faultFibers N r) ?_
  have sub : Set.range f ⊆ (U.map (QuotientGroup.mk' (span N A B)) : Set _) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hg x,rfl⟩
  exact Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)

theorem combined [IsMulCommutative (G ⧸ N)] (odd : Odd (Nat.card G))
    {A B : Subgroup G} {P Q : Subgroup (G ⧸ N)} {U : Subgroup N}
    (hp : ∀ x ∈ P, via N A B U x) (hq : ∀ x ∈ Q, via N A B U x) :
    wt (P ⊔ Q) - wt (over N (A ⊓ B)) ≤ wt (U ⊔ span N A B) - wt (span N A B) := by
  let L := P ⊔ Q
  have le : L ≤ over N A ⊓ over N B := by
    have step (x) (h : via N A B U x) : x ∈ over N A ⊓ over N B := by
      obtain ⟨_,_,a,ha,b,hb,e,d,_⟩ := h
      exact ⟨⟨a,ha,e⟩,⟨b,hb,d⟩⟩
    exact sup_le (fun x h => step x (hp x h)) (fun x h => step x (hq x h))
  choose g r using (fun x : L => repOf N (le x.property).1 (le x.property).2)
  let f : L → N ⧸ span N A B := fun x => proj N A B (g x)
  let V := (U ⊔ span N A B).map (QuotientGroup.mk' (span N A B))
  refine rangeBound f le_sup_right (faultFibers N r) ?_
  have h (x : L) (w : via N A B U x) : f x ∈ V := by
    obtain ⟨u,hu,e⟩ := w
    exact ⟨u,(show U ≤ U ⊔ span N A B from le_sup_left) hu,equivalent N e (r x)⟩
  exact cocycleCard P Q V f (odd.of_dvd_nat N.card_quotient_dvd_card)
    ((odd.of_dvd_nat N.card_subgroup_dvd_card).of_dvd_nat (span N A B).card_quotient_dvd_card)
    (faultZero N r) (faultAction N r) (fun x k => h x (hp x k)) (fun x k => h x (hq x k))

end
end OddCyclic
