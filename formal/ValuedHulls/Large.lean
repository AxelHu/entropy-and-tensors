import ValuedHulls.Mix
import ValuedHulls.Exchange

/-! Every superlevel of a non-Archimedean determinant coefficient satisfies
multiple exchange. Consequently one large value forces many large values. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {C I R Γ : Type*} [Fintype C] [Fintype I] [DecidableEq C] [DecidableEq I]
  [CommRing R] [LinearOrder Γ] {v : C × I → I → R} {h : R → Γ} {a : Γ}

def large (v : C × I → I → R) (h : R → Γ) (a : Γ) :=
  univ.filter fun σ => a ≤ h (volume (paint v σ))

@[simp] lemma mem_large {σ : C × I → C} :
    σ ∈ large v h a ↔ a ≤ h (volume (paint v σ)) := by simp [large]

lemma balanced_large (ha : h 0 < a) (σ : C × I → C) (he : σ ∈ large v h a) :
    Balanced (Fintype.card I) σ := by
  apply paint_balanced v
  intro e
  exact ha.not_ge (e ▸ mem_large.mp he)

lemma large_switch (ha : h 0 < a) (hn : ∀ x, h (-x) = h x)
    (hs : ∀ x y, h (x+y) ≤ max (h x) (h y)) : Switches univ (large v h a) := by
  intro σ hσ c _ b _ hcb s he
  let J := slots σ c \ s
  have hJ : J ⊆ slots σ c := sdiff_subset
  have hnot (x) (hx : σ x = b) : x ∉ J := fun hm =>
    hcb ((mem_slots.mp (hJ hm)).symm.trans hx)
  obtain ⟨z,hz,h₁,h₂⟩ := pick hs (mix v σ c b J)
    (fun x => tag b (v x)) (fun x => tag c (v x)) (slots σ b) (by
      intro x hx
      have h := mem_slots.mp hx
      simp [mix,h,hnot x h])
  let τ := fun x => if x ∈ J then b else if σ x = b then
    (if z x = tag b (v x) then b else c) else σ x
  have hz' : z = paint v τ := by
    funext x
    by_cases hx : σ x = b
    · have h := h₁ x (mem_slots.mpr hx)
      simp only [paint,τ,if_neg (hnot _ hx),if_pos hx]
      split
      · assumption
      exact h.resolve_left (by assumption)
    rw [h₂ _ (by simpa using hx)]
    by_cases hx' : x ∈ J <;> simp [mix,τ,paint,hx',hx]
  rw [hz',mix_same (balanced_large ha σ hσ) hn hcb hJ] at hz
  refine ⟨τ,mem_large.mpr ((mem_large.mp hσ).trans hz),?_,?_,?_⟩
  · intro x hx
    have h := mem_slots.mp (he hx)
    have hm : x ∉ J := fun e => (mem_sdiff.mp e).2 hx
    simp [τ,hm,h,hcb]
  · intro x hx
    simp only [mem_sdiff] at hx
    obtain ⟨h,h'⟩ := hx
    by_contra! e
    have hh : σ x ≠ b := by simpa using e
    by_cases hm : x ∈ J
    · exact hcb.symm (by simpa [τ,hm] using h)
    have he' : σ x = c := by simpa [τ,hm,hh] using h
    exact hm (mem_sdiff.mpr ⟨mem_slots.mpr he',h'⟩)
  intro e ec eb
  ext x
  by_cases hm : x ∈ J
  · simp [τ,hm,mem_slots.mp (hJ hm),ec.symm,eb.symm]
  by_cases hx : σ x = b
  · by_cases h : z x = tag b (v x) <;> simp [τ,hx,h,hm,ec.symm,eb.symm]
  simp [τ,hm,hx]

theorem large_count (ha : h 0 < a) (hn : ∀ x, h (-x) = h x)
    (hs : ∀ x y, h (x+y) ≤ max (h x) (h y)) (he : (large v h a).Nonempty) :
    (Fintype.card C).factorial ^ Fintype.card I ≤ #(large v h a) := by
  exact exchange_count (balanced_large ha) (large_switch ha hn hs) he

#print axioms large_count

end ValuedHulls
