import CharacterProfile.Realize
import Mathlib.Data.Finset.Max

/-! Simultaneous realization, with arbitrary increasing prescribed budgets. -/
noncomputable section
namespace CharacterProfile.Pairing
open Finset
open scoped Classical
variable {G W E : Type*} [Group G] [AddCommGroup W] [Fintype W]
variable (b : Pairing G W) (g : E → W) (n : E → ℕ)

def axes (S : Finset E) (x y : E → G) :=
  (∀ i ∈ S, b.val (x i) (y i) = g i) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → b.val (x i) (x j) = 0 ∧ b.val (x i) (y j) = 0 ∧
    b.val (y i) (x j) = 0 ∧ b.val (y i) (y j) = 0)

theorem orthogonal (S : Finset E)
    (budget : ∀ i ∈ S, b.persistent (g i) (n i))
    (length : ∀ i ∈ S, (Fintype.card W + 1) *
      (2*((S.filter fun j => n j ≤ n i).card - 1) + 2*Fintype.card W) ≤ n i) :
    ∃ x y, b.axes g S x y := by
  induction S using Finset.strongInductionOn with
  | _ S ind =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => 1,fun _ => 1,by simp [axes]⟩
    obtain ⟨i,hi,best⟩ := S.exists_max_image n ne
    obtain ⟨x,y,hx,hy⟩ := ind _ (erase_ssubset hi)
      (fun j hj => budget j (mem_of_mem_erase hj)) (fun j hj => by
        refine le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ?_ _)) _)) (length j (mem_of_mem_erase hj))
        exact card_le_card (filter_subset_filter _ (erase_subset _ _)))
    let T := (S.erase i).image x ∪ (S.erase i).image y
    have hT : (Fintype.card W + 1) * (T.card + 2*Fintype.card W) ≤ n i := by
      refine le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)) (length i hi)
      rw [filter_true_of_mem best, two_mul,← card_erase_of_mem hi]
      exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    obtain ⟨u,v,hu,hv,eq⟩ := realize (budget i hi) T hT
    refine ⟨Function.update x i u,Function.update y i v,?_,?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j; simpa using eq
      · simp only [Function.update_of_ne e,hx _ (mem_erase.mpr ⟨e,hj⟩)]
    · intro j hj k hk ne
      by_cases e : j = i
      · subst j
        have xk : x k ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr ⟨ne.symm,hk⟩))
        have yk : y k ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨ne.symm,hk⟩))
        simp [Function.update_of_ne ne.symm,hu _ xk,hv _ xk,hu _ yk,hv _ yk]
      by_cases f : k = i
      · subst k
        have xj : x j ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr ⟨ne,hj⟩))
        have yj : y j ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨ne,hj⟩))
        simp [Function.update_of_ne e,b.skew (x j),b.skew (y j),hu _ xj,hv _ xj,hu _ yj,hv _ yj]
      simpa only [Function.update_of_ne e,Function.update_of_ne f] using
        hy _ (mem_erase.mpr ⟨e,hj⟩) _ (mem_erase.mpr ⟨f,hk⟩) ne

end CharacterProfile.Pairing
