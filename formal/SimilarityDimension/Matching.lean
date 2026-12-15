import SimilarityDimension.NoJumps

/-! A finite maximal matching hits every admissible pair. No division by small atom probabilities is needed. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {Ω : Type*} [Fintype Ω]

def Moves (τ : Ω → Ω) (x : Ω) := τ x ≠ x
def Compatible (P : Ω → Ω → Prop) (τ : Ω → Ω) :=
  Function.Involutive τ ∧ ∀ x, Moves τ x → P x (τ x)

theorem maximal_matching (P : Ω → Ω → Prop) (sym : ∀ x y, P x y → P y x)
    (irr : ∀ x, ¬P x x) :
    ∃ τ : Ω → Ω, Compatible P τ ∧ ∀ x y, P x y → Moves τ x ∨ Moves τ y := by
  let opts := univ.filter (Compatible P)
  have hi : id ∈ opts := mem_filter.mpr ⟨mem_univ _,(fun _ => rfl),fun _ h => (h rfl).elim⟩
  obtain ⟨τ,hτ,hm⟩ := exists_max_image opts
    (fun t => (univ.filter (Moves t)).card) ⟨id,hi⟩
  obtain ⟨hf,hp⟩ := (mem_filter.mp hτ).2
  refine ⟨τ,⟨hf,hp⟩,fun x y h => ?_⟩
  by_contra! he
  unfold Moves at he
  push Not at he
  have hne : x ≠ y := by rintro rfl;exact irr _ h
  let t (z : Ω) := if z = x then y else if z = y then x else τ z
  have tx : t x = y := by simp [t]
  have ty : t y = x := by simp [t,hne.symm]
  have tn (z : Ω) (h₁ : z ≠ x) (h₂ : z ≠ y) : t z = τ z := by simp [t,h₁,h₂]
  have ht : t ∈ opts := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro z
      by_cases h₁ : z = x
      · rw [h₁,tx,ty]
      by_cases h₂ : z = y
      · rw [h₂,ty,tx]
      rw [tn z h₁ h₂,tn (τ z)
        (by rw [Ne,hf.eq_iff,he.1];exact h₁) (by rw [Ne,hf.eq_iff,he.2];exact h₂),hf]
    · intro z hz
      by_cases h₁ : z = x
      · rwa [h₁,tx]
      by_cases h₂ : z = y
      · rw [h₂,ty]; exact sym _ _ h
      unfold Moves at hz
      rw [tn z h₁ h₂] at hz ⊢
      exact hp _ hz
  apply (hm t ht).not_gt
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨_,h₁⟩ := mem_filter.mp hz
    have h₂ := tn z (by rintro rfl;exact h₁ he.1) (by rintro rfl;exact h₁ he.2)
    exact mem_filter.mpr ⟨mem_univ _,fun e => h₁ (h₂.symm.trans e)⟩
  intro sub
  exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,show Moves t x from
    fun e => hne (e.symm.trans tx)⟩))).2 he.1

end SimilarityDimension
