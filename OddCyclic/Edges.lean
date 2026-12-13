import OddCyclic.Stairs

/-! # Representatives of the 34 defect over the three kinds of edges -/
namespace OddCyclic
open Subgroup
noncomputable section
variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
variable {A B C D : Subgroup G} {x y : G ⧸ N}

lemma along (h : x ∈ over N (A ⊓ B)) (p : via N C D (span N A B) x)
    (q : via N C D (span N A B) y) : via N C D (span N A B) (x*y) := by
  obtain ⟨u,hu,r⟩ := p
  obtain ⟨v,hv,t⟩ := q
  apply repMulMem N r t hu
  intro a ha
  rw [←ha] at h
  exact turn_span N (over_le N inf_le_left h) (over_le N inf_le_right h) hv

omit [IsMulCommutative N] in
lemma straight {U : Subgroup N} (h : under N A ≤ U)
    (k : x ∈ over N (A ⊓ C) ⊓ over N (A ⊓ D)) : via N C D U x := by
  rw [inf_comm A C,inf_comm A D] at k
  obtain ⟨u,hu,r⟩ := shared N k
  exact ⟨u,h hu,r⟩

lemma mixed (h : x ∈ over N (A ⊓ B) ⊓ (over N (A ⊓ C) ⊓ over N (B ⊓ D))) :
    via N C D (span N A B) x := by
  obtain ⟨a,ha,e⟩ := h.1
  obtain ⟨c,hc,d⟩ := h.2.1
  obtain ⟨b,hb,k⟩ := h.2.2
  obtain ⟨u,r,j⟩ := mkRep N hc.2 hb.2 d k
  let s : N := ⟨c*a⁻¹,kernel N (d.trans e.symm)⟩
  let t : N := ⟨a*b⁻¹,kernel N (e.trans k.symm)⟩
  exact ⟨u,mem_sup.mpr ⟨s,A.mul_mem hc.1 (A.inv_mem ha.1),t,B.mul_mem ha.2 (B.inv_mem hb.1),
    Subtype.ext (show (c*a⁻¹)*(a*b⁻¹)=u.val by rw [j]; group)⟩,r⟩

variable [Finite G] [IsMulCommutative (G ⧸ N)] [IsCyclic (G ⧸ N)]
local notation "X" => over N (A ⊓ B)
local notation "Y" => over N (A ⊓ C)
local notation "Z" => over N (B ⊓ C)
local notation "P" => over N (A ⊓ D)
local notation "Q" => over N (B ⊓ D)

lemma bridgeVia (h : x ∈ X ⊓ cross Y Z P Q) : via N C D (span N A B) x := by
  unfold cross at h
  rw [distribute] at h
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp h
  refine along N ha.1 (mixed N ha) ?_
  rw [inf_comm A B] at hb
  have r := mixed N hb
  rwa [span,sup_comm] at r

variable (A B C D)

theorem activeComparison (o : Odd (Nat.card G)) :
    ClassThree.wt (active X Y Z P Q) - ClassThree.wt (over N (C ⊓ D)) ≤
    ClassThree.wt (span N A B ⊔ span N C D) - ClassThree.wt (span N C D) := by
  apply combined N o
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hx
    exact along N ha.1 (bridgeVia N ha) (straight N le_sup_left hb)
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hx
    exact along N ha.1 (bridgeVia N ha) (straight N le_sup_right hb)

end
end OddCyclic
