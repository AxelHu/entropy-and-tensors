import ValuedHulls.Centers
import ValuedHulls.Cells

/-! Each unordered partition with its designated singleton fixed has at most k! labellings. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E X C : Type*} [Fintype X] [Fintype C] {d : ℕ} {σ τ : X → C}

lemma relabel (u : Option X ≃ E) (hs : Balanced (d+1) σ)
    (he : parts u σ = parts u τ) : ∃ π : Equiv.Perm C, π ∘ σ = τ := by
  have hm (c) : ∃ b, cell u τ b = cell u σ c := by
    have hp : cell u σ c ∈ parts u τ :=
      he ▸ mem_parts.mpr (.inr ⟨_,rfl⟩)
    exact (mem_parts.mp hp).resolve_left (cell_ne_root u σ c)
  choose f hf using hm
  have hi : Function.Injective f := by
    intro c b h
    apply cell_injective u (Nat.succ_pos _) hs
    rw [← hf,← hf,h]
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨π,?_⟩
  funext x
  have h : u (some x) ∈ cell u τ (f (σ x)) := by rw [hf]; simp
  exact (mem_cell _ _ _ _).mp h |>.symm

lemma unlabel (u : Option X ≃ E) (F : Finset (X → C))
    (hf : ∀ σ ∈ F, Balanced (d+1) σ)
    (hc : (Fintype.card C).factorial ^ (d+1) ≤ #F) :
    (Fintype.card C).factorial ^ d ≤ #(F.image (parts u)) := by
  have h : #F ≤ (Fintype.card C).factorial * #(F.image (parts u)) := by
    refine card_le_mul_card_image _ _ ?_
    intro S hS
    obtain ⟨σ,hs,rfl⟩ := mem_image.mp hS
    let g (π : Equiv.Perm C) := π ∘ σ
    rw [← Fintype.card_perm,← card_univ]
    apply card_le_card_of_surjOn g
    intro τ hτ
    obtain ⟨π,hπ⟩ := relabel u (hf _ hs) (mem_filter.mp hτ).2.symm
    exact ⟨π,mem_univ _,hπ⟩
  rw [pow_succ'] at hc
  exact Nat.le_of_mul_le_mul_left (hc.trans h) (Nat.factorial_pos _)

end ValuedHulls
