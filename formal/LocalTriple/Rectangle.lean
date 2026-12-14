import LocalTriple.Foot

/-! # A two-slice rectangle in a finite set -/
namespace LocalTriple
variable {α : Type*} [Finite α]

lemma bisect {F U : Set α} (τ : α ≃ α) (inv : ∀ x, τ x ∈ F ↔ x ∈ F)
    (flip : ∀ x ∈ F, τ x ∈ U ↔ x ∉ U) :
    F.ncard = 2 * (F ∩ U).ncard := by
  have e : τ '' (F ∩ U) = F \ U := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hu⟩,rfl⟩
      exact ⟨(inv _).mpr hy,fun h => ((flip _ hy).mp h) hu⟩
    · intro h
      have hy : τ.symm x ∈ F := (inv _).mp (by simpa using h.1)
      refine ⟨τ.symm x,⟨hy,?_⟩,τ.apply_symm_apply x⟩
      by_contra hn
      exact h.2 (by simpa using (flip _ hy).mpr hn)
  have a := Set.ncard_inter_add_ncard_diff_eq_ncard F U
  rw [←e,Set.ncard_image_of_injective _ τ.injective] at a
  omega

private lemma rectangle_num {e a l r s : ℕ} (ha : a ≤ e)
    (hl : l ≤ 2*a+1) (hr : e+l ≤ r+a) (hs : e+a ≤ s) :
    e*(2*l) ≤ r*s := by
  rcases eq_or_lt_of_le ha with h|h
  · subst e
    exact (show a*(2*l) = l*(a+a) by ring).trans_le (Nat.mul_le_mul (by omega) hs)
  · have h₁ := Nat.mul_le_mul_left (e+a) hr
    have h₂ := Nat.mul_le_mul_left r hs
    have h₃ : l ≤ e+a := by omega
    have h₄ : e*l + a*(e+a) ≤ e*(e+a) + a*l := by
      have m := Nat.mul_le_mul_left (e-a) h₃
      rw [Nat.sub_mul,Nat.sub_mul] at m
      have m₁ := Nat.mul_le_mul_right (e+a) ha
      omega
    nlinarith only [h₁,h₂,h₄]

theorem rectangle {U V F : Set α} (hu : F.ncard = 2*(F ∩ U).ncard)
    (hv : (F ∩ V).ncard = 2*(F ∩ V ∩ U).ncard)
    (gap : F.ncard ≤ 2*(F ∩ V).ncard + 2) :
    (U ∩ V).ncard * F.ncard ≤ U.ncard * V.ncard := by
  let E := U ∩ V
  let a := (F ∩ V ∩ U).ncard
  have ha : a ≤ E.ncard := Set.ncard_le_ncard (fun x hx => ⟨hx.2,hx.1.2⟩)
  have hr : E.ncard + (F ∩ U).ncard ≤ U.ncard + a := by
    have e : E ∩ (F ∩ U) = F ∩ V ∩ U := by unfold E;ext;simp;tauto
    have h : E ∪ (F ∩ U) ⊆ U :=
      Set.union_subset Set.inter_subset_left Set.inter_subset_right
    rw [←Set.ncard_union_add_ncard_inter,e]
    exact Nat.add_le_add_right (Set.ncard_le_ncard h) _
  have hs : E.ncard + (F ∩ V).ncard ≤ V.ncard + a := by
    have e : E ∩ (F ∩ V) = F ∩ V ∩ U := by unfold E;ext;simp;tauto
    have h : E ∪ (F ∩ V) ⊆ V :=
      Set.union_subset Set.inter_subset_right Set.inter_subset_right
    rw [←Set.ncard_union_add_ncard_inter,e]
    exact Nat.add_le_add_right (Set.ncard_le_ncard h) _
  change (F ∩ V).ncard = 2*a at hv
  rw [hu]
  have hs' : E.ncard + a ≤ V.ncard := by omega
  exact rectangle_num ha (by omega) hr hs'

end LocalTriple
