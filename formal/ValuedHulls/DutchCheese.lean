import ValuedHulls.Hulls

/-! The non-Archimedean Dutch cheese bound of Chernikov and Mennen,
with a common singleton in all the counted partitions. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E D K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype D] [Fintype E]

theorem dutch_cheese (ν : Valuation K Γ) (v : E → D → K) {k : ℕ}
    (h : Fintype.card E = k * (Fintype.card D + 1) + 1) :
    ∃ e : E, ∃ F : Finset (Finset (Finset E)),
      k.factorial ^ Fintype.card D ≤ #F ∧
      ∀ P ∈ F, Tverberg ν v (k+1) P ∧ {e} ∈ P ∧ ∀ S ∈ P, InHull ν v S (v e) := by
  let a : Pos (Fin k) (Option D) ≃ E := Fintype.equivOfCardEq (by
    simp [Pos,Fintype.card_prod,h])
  obtain ⟨π,H,hH,hs⟩ := many_centered ν (lift v ∘ a)
  let u := π.trans a
  refine ⟨u none,H.image (parts u),?_,?_⟩
  · rw [Fintype.card_option] at hH
    have hm : ∀ σ ∈ H, Balanced (Fintype.card D+1) σ :=
      fun σ hσ => by simpa using (hs σ hσ).1
    simpa using unlabel u H hm hH
  intro P hp
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hp
  obtain ⟨hm,hh⟩ := hs σ hσ
  rw [Fintype.card_option] at hm
  rw [show k+1 = Fintype.card (Fin k)+1 by simp]
  apply parts_good _ hm
  intro c
  obtain ⟨t,ht,he⟩ := hh c
  exact hull_of_center u c t ht he

#print axioms dutch_cheese

end ValuedHulls
