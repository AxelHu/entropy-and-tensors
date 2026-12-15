import CircuitProof.Decode

/-! A fixed four-slot source suffices. All outputs are tracked positively;
the enlarged calculus always succeeds, and the ordinary one succeeds
exactly when the graph is three-colourable. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof.Colouring
noncomputable section
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E]


lemma complete3 (a b : Palette) (ne : a ≠ b) : ∃ c : Palette, ∀ d : Palette,
    ((if a = d then 1 else 0) + (if b = d then 1 else 0) +
    (if c = d then 1 else 0) + (if 0 = d then 1 else 0) +
    (if 1 = d then 1 else 0) + (if 2 = d then 1 else 0) : F) = 0 := by
  revert a b; decide

lemma size : 3 ≤ Fintype.card Colour := by decide

variable {l r : E → V}

theorem encode (h : Colourable l r) : Proves (request l r) := by
  obtain ⟨col,ok⟩ := h
  choose t ht using fun e ↦ complete3 _ _ (ok e)
  let a : Node V E → Palette := Sum.elim (Sum.elim col t) id
  let S := fun c ↦ {j : Site V E | a j.1 = c}
  apply proof_of_cut size (fun _ ↦ 0)
  refine ⟨Palette,inferInstance,S,
    fun j _ ↦ ⟨a j.1,rfl,fun _ hc ↦ Eq.symm hc⟩,fun c ↦ ⟨?_,?_⟩⟩
  · apply (rows_iff _).mpr
    refine ⟨fun _ _ _ ↦ Iff.rfl,fun e ↦ ?_⟩
    have gl : ∀ i, flag (S c) (core i) = if a i = c then 1 else 0 := by
      intro i
      by_cases u : a i = c <;> simp [flag,core,S,u]
    simp only [Six,Function.comp_apply,gl]
    exact ht e c
  · intro rich
    obtain ⟨⟨i,j⟩,hi,_,bad⟩ := rich (some c)
    change a i = c at hi
    cases i with
    | inl v => contradiction
    | inr d =>
      change d = c at hi
      subst d
      cases j with
      | none => contradiction
      | some j =>
        by_cases h : j = some c <;> simp [forbidden,h] at bad

theorem always_extra (l r : E → V) : Extra (request l r) := by
  apply extra_of_balance size
  refine ⟨Set.univ,Set.Subset.rfl,(rows_iff _).mpr ⟨fun _ _ _ ↦ Iff.rfl,fun e ↦ ?_⟩⟩
  simp [Six,flag,add_self]

theorem reduction (l r : E → V) :
    Extra (request l r) ∧ (Proves (request l r) ↔ Colourable l r) :=
  ⟨always_extra l r,decode,encode⟩

lemma separate_tag (a b : Tag) : ∃ t : Tag, t ≠ a ∧ t ≠ b := by
  revert a b; decide

theorem nonzero (l r : E → V) (i : Site V E) : read (rows l r) i ≠ 0 := by
  rcases i with ⟨v,a⟩
  obtain ⟨t,h,_⟩ := separate_tag a a
  intro bad
  have e := congrFun bad (point (Sum.inr (v,a,t)))
  rw [read_point] at e
  simp [rows,point,h.symm] at e

theorem distinct (l r : E → V) : Function.Injective (read (rows l r)) := by
  rintro ⟨v,a⟩ ⟨w,b⟩ eq
  by_contra h
  obtain ⟨t,h₁,h₂⟩ := separate_tag a b
  have aux : (w,b) ≠ (v,a) := Ne.symm h
  have e := congrFun eq (point (Sum.inr (v,a,t)))
  rw [read_point,read_point] at e
  simp only [rows,Pi.add_apply,point,if_neg aux,
    if_neg (show (v,a) ≠ (v,t) from fun u ↦ h₁ (congrArg Prod.snd u.symm)),
    if_neg (show (w,b) ≠ (v,t) from fun u ↦ h₂ (congrArg Prod.snd u.symm))] at e
  simp at e

end
end CircuitProof.Colouring
