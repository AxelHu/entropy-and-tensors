import ProductFlags.SetTransform

/-! One strict increase in a product set costs the two old cardinalities. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

private theorem on_sets {U V H J : Finset G} (hh : H ⊆ J)
    (hu : U ⊆ J) (hv : V ⊆ J) (h : (1 : G) ∉ H) (hs : U ⊆ H ∨ V ⊆ H)
    (hm : ∀ u ∈ U, ∀ v ∈ V, u*v ∈ H) : #U + #V ≤ #J := by
  rcases hs with h₁|h₂
  · have e := avoid_sets U (H ∩ V) H h h₁ inter_subset_left
      (fun u e₁ v e₂ => hm u e₁ v (mem_inter.mp e₂).2)
    have := card_le_card (union_subset hh hv)
    have := card_union_add_card_inter H V
    omega
  · have e := avoid_sets (H ∩ U) V H h inter_subset_left h₂
      (fun u e₁ v e₂ => hm u (mem_inter.mp e₁).2 v e₂)
    have := card_le_card (union_subset hh hu)
    have := card_union_add_card_inter H U
    omega

theorem group_jump {A B C D : Finset G} (ha : A ⊆ C) (hb : B ⊆ D)
    (hp : A * B ≠ C * D) : #A + #B ≤ #(C * D) := by
  have h : ∃ x ∈ C, ∃ y ∈ D, x * y ∉ A * B ∧
      ((∀ b ∈ B, x*b ∈ A*B) ∨ ∀ a ∈ A, a*y ∈ A*B) := by
    apply Classical.byContradiction
    intro hn
    refine hp (Subset.antisymm (mul_subset_mul ha hb) ?_)
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
    by_contra hxy
    refine hn ⟨x,hx,y,hy,hxy,Or.inl ?_⟩
    intro b eb
    exact Classical.byContradiction fun hxb => hn
      ⟨x,hx,b,hb eb,hxb,Or.inr (fun a ea => mem_mul.mpr ⟨a,ea,b,eb,rfl⟩)⟩
  obtain ⟨x,hx,y,hy,hxy,he⟩ := h
  let L := fun u => x⁻¹ * u
  let R := fun v => v * y⁻¹
  let F := L ∘ R
  have hl : Function.Injective L := fun _ _ => mul_left_cancel
  have hr : Function.Injective R := fun _ _ => mul_right_cancel
  have hf : Function.Injective F := hl.comp hr
  rw [← card_image_of_injective A hl, ← card_image_of_injective B hr,
    ← card_image_of_injective (C*D) hf]
  refine on_sets (H := (A*B).image F) (image_mono F (mul_subset_mul ha hb)) ?_ ?_ ?_ ?_ ?_
  · intro a ea
    obtain ⟨u,eu,rfl⟩ := mem_image.mp ea
    exact mem_image.mpr ⟨u*y,mem_mul.mpr ⟨u,ha eu,y,hy,rfl⟩,by simp [F,L,R]⟩
  · intro b eb
    obtain ⟨v,ev,rfl⟩ := mem_image.mp eb
    exact mem_image.mpr ⟨x*v,mem_mul.mpr ⟨x,hx,v,hb ev,rfl⟩,by simp [F,L,R,← mul_assoc]⟩
  · intro h₁
    obtain ⟨z,ez,hz⟩ := mem_image.mp h₁
    exact hxy ((hf (hz.trans (show 1 = F (x*y) by simp [F,L,R]))) ▸ ez)
  · rcases he with e|e
    · right
      intro b eb
      obtain ⟨v,ev,rfl⟩ := mem_image.mp eb
      exact mem_image.mpr ⟨x*v,e v ev,by simp [F,L,R,← mul_assoc]⟩
    · left
      intro a ea
      obtain ⟨u,eu,rfl⟩ := mem_image.mp ea
      exact mem_image.mpr ⟨u*y,e u eu,by simp [F,L,R]⟩
  · intro a ea b eb
    obtain ⟨u,eu,rfl⟩ := mem_image.mp ea
    obtain ⟨v,ev,rfl⟩ := mem_image.mp eb
    exact mem_image.mpr ⟨u*v,mem_mul.mpr ⟨u,eu,v,ev,rfl⟩,by simp [F,L,R,mul_assoc]⟩

end ProductFlags
