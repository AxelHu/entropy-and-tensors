import ProductFlags.Transfer
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! The set version uses the same dimension-free termination argument. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

omit [Group G] in
private theorem set_balance (U : Finset G) (f : G → G) (hf : Function.Injective f) :
    #(U ∪ U.image f) + #(U.filter fun x => f x ∈ U) = #U + #U := by
  have i : (U.filter fun x => f x ∈ U).image f = U ∩ U.image f := by
    ext z
    simp only [mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨h,x,hx,rfl⟩
    · rintro ⟨h,x,hx,rfl⟩
      exact ⟨x,⟨hx,h⟩,rfl⟩
  rw [← card_image_of_injective (U.filter fun x => f x ∈ U) hf, i, card_union_add_card_inter,
    card_image_of_injective U hf]

theorem avoid_sets (U V H : Finset G)
    (hne : (1 : G) ∉ H) (hu : U ⊆ H) (hv : V ⊆ H)
    (hp : ∀ x ∈ U, ∀ y ∈ V, x * y ∈ H) :
    #U + #V ≤ #H := by
  let P := fun a b : ℕ => ∃ X Y : Finset G, X ⊆ H ∧ Y ⊆ H ∧
      (∀ x ∈ X, ∀ y ∈ Y, x * y ∈ H) ∧ #X = a ∧ #Y = b
  refine transfer (P := P) (fun {a b} ⟨X,Y,hx,hy,_,ha,hb⟩ => ?_) ?_
    ⟨U,V,hu,hv,hp,rfl,rfl⟩
  · exact ⟨ha ▸ card_le_card hx, hb ▸ card_le_card hy⟩
  rintro a b ⟨X,Y,hx,hy,prod,rfl,rfl⟩ bad
  obtain ⟨z, hz⟩ : (X ∩ Y).Nonempty := by
    apply card_pos.mp
    have := card_union_add_card_inter X Y
    have := card_le_card (union_subset hx hy)
    omega
  obtain ⟨zx, zy⟩ := mem_inter.mp hz
  let R := fun x => x * z
  let L := fun y => z * y
  have hr : Function.Injective R := fun _ _ => mul_right_cancel
  have hl : Function.Injective L := fun _ _ => mul_left_cancel
  have hxr : X ∪ X.image R ⊆ H := union_subset hx (by
    intro t ht; obtain ⟨x,ex,rfl⟩ := mem_image.mp ht
    exact prod x ex z zy)
  have hyl : Y ∪ Y.image L ⊆ H := union_subset hy (by
    intro t ht; obtain ⟨y,ey,rfl⟩ := mem_image.mp ht
    exact prod z zx y ey)
  have hstrict : #X < #(X ∪ X.image R) := by
    by_contra! es
    have em : X.image R = X ∪ X.image R :=
      eq_of_subset_of_card_le subset_union_right ((card_image_of_injective X hr).symm ▸ es)
    obtain ⟨x,ex,hxz⟩ := mem_image.mp
      (show z ∈ X.image R by rw [em]; exact mem_union_left _ zx)
    have : x = 1 := hr (hxz.trans (one_mul z).symm)
    exact hne (hx (this ▸ ex))
  refine ⟨_,_,_,_, ⟨X ∪ X.image R, Y.filter fun y => L y ∈ Y, hxr,
    Subset.trans (filter_subset _ _) hy, ?_,rfl,rfl⟩,
    ⟨X.filter fun x => R x ∈ X, Y ∪ Y.image L, Subset.trans (filter_subset _ _) hx, hyl,
    ?_,rfl,rfl⟩,
    set_balance X R hr, (Nat.add_comm _ _).trans (set_balance Y L hl), hstrict⟩
  · intro x ex y ey
    rcases mem_union.mp ex with h|h
    · exact prod x h y (mem_filter.mp ey).1
    obtain ⟨a,ea,rfl⟩ := mem_image.mp h
    change a * z * y ∈ H
    rw [mul_assoc]
    exact prod a ea _ (mem_filter.mp ey).2
  · intro x ex y ey
    rcases mem_union.mp ey with h|h
    · exact prod x (mem_filter.mp ex).1 y h
    obtain ⟨b,eb,rfl⟩ := mem_image.mp h
    change x * (z * b) ∈ H
    rw [← mul_assoc]
    exact prod _ (mem_filter.mp ex).2 b eb

end ProductFlags
