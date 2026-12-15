import ValuedHulls.Volume

/-! Ultrametric multilinearity applied to a coefficient of the volume. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E R Γ : Type*} [Fintype E] [DecidableEq E] [CommRing R] [LinearOrder Γ]
  {h : R → Γ}

lemma negate_at (w : E → E → R) (a : E) :
    volume (Function.update w a (-w a)) = -volume w := by
  have he : array (Function.update w a (-w a)) =
      (array w).updateCol a ((-1:R) • w a) := by
    ext i j
    by_cases e : j = a
    · subst j
      simp
    simp [e]
  rw [volume,he,Matrix.det_updateCol_smul,neg_one_mul]
  have he' : (array w).updateCol a (w a) = array w := by
    ext i j
    by_cases e : j = a
    · subst j
      simp
    simp [e]
  rw [he']
  rfl

omit [LinearOrder Γ] in
lemma ignore_sign (hn : ∀ x, h (-x) = h x) (w : E → E → R) (S : Finset E) :
    h (volume (fun x => if x ∈ S then -w x else w x)) = h (volume w) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    let z := fun x => if x ∈ S then -w x else w x
    have hu : (fun x => if x ∈ insert a S then -w x else w x) =
        Function.update z a (-z a) := by
      funext x
      by_cases e : x = a
      · subst x
        simp [z,ha]
      simp [e,z]
    rw [hu,negate_at,hn]
    exact ih

lemma pick (hs : ∀ x y, h (x+y) ≤ max (h x) (h y))
    (w a b : E → E → R) (S : Finset E) (he : ∀ x ∈ S, w x = a x + b x) :
    ∃ z : E → E → R, h (volume w) ≤ h (volume z) ∧
      (∀ x ∈ S, z x = a x ∨ z x = b x) ∧ (∀ x ∉ S, z x = w x) := by
  induction S using Finset.induction_on generalizing w with
  | empty => exact ⟨w,le_rfl,by simp,by simp⟩
  | @insert i S hi ih =>
    have h' : ∃ y, h (volume w) ≤ h (volume (Function.update w i y)) ∧
        (y = a i ∨ y = b i) := by
      rw [expand w i _ _ (he i (mem_insert_self _ _))]
      rcases le_max_iff.mp (hs (volume (Function.update w i (a i)))
        (volume (Function.update w i (b i)))) with l | r
      · exact ⟨_,l,Or.inl rfl⟩
      exact ⟨_,r,Or.inr rfl⟩
    obtain ⟨y,hm,hy⟩ := h'
    obtain ⟨z,hz,h₁,h₂⟩ := ih (Function.update w i y) (by
      intro x hx
      have e : x ≠ i := by rintro rfl; exact hi hx
      rw [Function.update_of_ne e,he _ (mem_insert_of_mem hx)])
    refine ⟨z,hm.trans hz,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rwa [h₂ _ hi,Function.update_self]
      exact h₁ x hx
    intro x hx
    rw [mem_insert,not_or] at hx
    rw [h₂ x hx.2,Function.update_of_ne hx.1]

end ValuedHulls
