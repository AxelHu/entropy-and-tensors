import LocalTriple.Envelope

/-! # Width estimates from moving one marked point and swapping two -/
namespace LocalTriple.Env
open Subgroup
variable {K : Type*} [Group K] [Finite K] (J Y Z : Subgroup K)

lemma boundA : (foot (A J Y Z) (D J Y Z)).ncard ≤ Z.relIndex J + 1 := by
  rw [←size_S J Y Z]
  refine marker _ _ _ (u Y Z) le_rfl (Set.mem_insert_of_mem _ (ul J Y Z)) ?_
  have eq : W J Y Z = S J Y Z \ {u Y Z} := by
    ext z
    have e : v Y Z ≠ u Y Z := by simp [v,u]
    simp only [W,S,P,Set.mem_insert_iff,Set.mem_diff,Set.mem_singleton_iff]
    grind
  intro f hf hp
  unfold D
  rw [eq]
  exact keep_del hf hp

lemma boundB : (foot (B J Y Z) (D J Y Z)).ncard ≤ Y.relIndex J + 1 := by
  rw [←size_R J Y Z]
  exact marker _ _ _ (v Y Z) inf_le_right (Set.mem_insert_of_mem _ (vn J Y Z))
    (fun _ hf hp => keep_add hf.1 hp)

lemma boundX : 2 ≤ (foot (A J Y Z ⊓ B J Y Z) (D J Y Z)).ncard := by
  classical
  let f : G Y Z := (1,Equiv.swap (u Y Z) (v Y Z))
  have ha : f ∈ A J Y Z := keep_swap K (p:=u Y Z) (q:=v Y Z) (s:=S J Y Z)
    (iff_of_true (Set.mem_insert_of_mem _ (ul J Y Z)) (Set.mem_insert _ _))
  have hb : f ∈ B J Y Z := by
    refine ⟨keep_swap K (p:=u Y Z) (q:=v Y Z) (s:=P J Y Z) ?_,
      keep_swap K (p:=u Y Z) (q:=v Y Z) (s:=R J Y Z) (iff_of_true (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (vn J Y Z)))⟩
    exact iff_of_false (fun h => h.2 rfl) (fun h => vl J Y Z h.1)
  have hd : f ∉ D J Y Z := by
    intro h
    have eq : f.2 (u Y Z) = v Y Z := Equiv.swap_apply_left _ _
    exact uw J Y Z ((kept.mp h _).mp (eq.symm ▸ vw J Y Z))
  apply Set.one_lt_ncard_iff_nontrivial.mpr
  refine ⟨_,origin _ _,_,⟨f,⟨ha,hb⟩,rfl⟩,?_⟩
  rw [ne_eq,QuotientGroup.eq,inv_one,one_mul]
  exact hd

end LocalTriple.Env
