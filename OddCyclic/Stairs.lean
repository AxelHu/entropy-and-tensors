import OddCyclic.Comparison

/-! # The two triple-intersection deficits -/
namespace OddCyclic
open Subgroup ClassThree
noncomputable section
variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
variable {A B C D : Subgroup G}

omit [Finite G] [IsMulCommutative N] in
lemma shared {x : G ⧸ N}
    (p : x ∈ over N (A ⊓ C) ⊓ over N (B ⊓ C)) :
    via N A B (under N C) x := by
  obtain ⟨u,a,ha,b,hb,e,d,j⟩ := repOf N p.1 p.2
  exact ⟨u,show u ∈ under N C by
    change u.val ∈ C
    rw [j]; exact C.mul_mem ha.2 (C.inv_mem hb.2),
    ⟨a,ha.1,b,hb.1,e,d,j⟩⟩

lemma stair {L : Subgroup (G ⧸ N)} {V : Subgroup N}
    (le : L ≤ over N (A ⊓ C) ⊓ over N (B ⊓ C))
    (h : ∀ x ∈ L, via N A B V x) :
    wt L - wt (over N (A ⊓ B ⊓ C)) ≤
    wt (under N C ⊓ (span N A B ⊔ V)) - wt (cap (under N A) (under N B) (under N C)) := by
  have eq : (A ⊓ C) ⊓ (B ⊓ C) = A ⊓ B ⊓ C := by
    ext x; simp only [Subgroup.mem_inf];tauto
  rw [←eq]
  refine direct N (A := A ⊓ C) (B := B ⊓ C) ?_ ?_
  · refine sup_le (le_inf ?_ ?_) (le_inf ?_ ?_)
    · exact fun _ h => h.2
    · exact fun u h => (show under N A ≤ span N A B ⊔ V from
        (show under N A ≤ span N A B from le_sup_left).trans le_sup_left) h.1
    · exact fun _ h => h.2
    · exact fun u h => (show under N B ≤ span N A B ⊔ V from
        (show under N B ≤ span N A B from le_sup_right).trans le_sup_left) h.1
  intro x hx
  obtain ⟨v,hv,k⟩ := h x hx
  obtain ⟨u,r⟩ := repOf N (le hx).1 (le hx).2
  refine ⟨u,?_,r⟩
  obtain ⟨a,ha,b,hb,e,d,j⟩ := r
  have hu := compareReps N (show Rep N A B x u from ⟨a,ha.1,b,hb.1,e,d,j⟩) k
  exact ⟨show u.val ∈ C by rw [j]; exact C.mul_mem ha.2 (C.inv_mem hb.2),
    mem_sup.mpr ⟨_,hu,_,hv,div_mul_cancel _ _⟩⟩

section
variable (A B C D)
local notation "X" => over N (A ⊓ B)
local notation "Y" => over N (A ⊓ C)
local notation "Z" => over N (B ⊓ C)
local notation "P" => over N (A ⊓ D)
local notation "Q" => over N (B ⊓ D)

theorem third [IsMulCommutative (G ⧸ N)] :
    wt (triple X Y Z P Q) - wt (over N (A ⊓ B ⊓ C)) ≤
    wt (under N C ⊓ (span N A B ⊔ under N D)) - wt (cap (under N A) (under N B) (under N C)) := by
  refine stair N (V := under N D) inf_le_right ?_
  intro x hx
  obtain ⟨t,ht,s,hs,e⟩ := mem_sup.mp hx.1
  obtain ⟨u,hu,r⟩ := shared N hs
  rw [←e,mul_comm]
  exact ⟨u,hu,repRight N r ht⟩

theorem fourth [IsMulCommutative (G ⧸ N)] :
    wt (double X P Q) - wt (over N (A ⊓ B ⊓ D)) ≤
    wt (under N D ⊓ span N A B) - wt (cap (under N A) (under N B) (under N D)) := by
  have h := stair N (A := A) (B := B) (C := D) (L := double X P Q) (V := span N A B)
    inf_le_right (fun x hx => ⟨1,one_mem _,repOfInter N hx.1⟩)
  rw [sup_idem] at h
  exact h
end

end
end OddCyclic
