import SecondTransition.Columns

noncomputable section
namespace SecondTransition
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] {ι : Type} {a b c d E n g h t : ℕ}
variable {F P T : Submodule K V} {R L M : Submodule K W} {A : Submodule K Z}

variable [FiniteDimensional K V] {s : Finset ι} {X : ι → Submodule K V}

lemma growing (P T F : Submodule K V) :
    residue F (P ⊔ T) = residue F T + residue (F ⊔ T) P := by
  have h0 := residue_eq F (P ⊔ T)
  have h1 := residue_eq F T
  have h2 := residue_eq (F ⊔ T) P
  rw [sup_comm T F] at h1
  rw [sup_assoc,sup_comm T F] at h0
  omega

lemma suppressed (h : T ≤ F) (P : Submodule K V) : residue F P ≤ residue T P := by
  have h₀ := Submodule.finrank_mono (inf_le_inf_left P h)
  unfold residue
  omega

lemma group_budget (hc : ∀ i ∈ s, residue F (X i) ≤ d) :
    residue F (s.sup X) ≤ s.card*d := by
  induction s using Finset.induction_on with
  | empty => rw [sup_empty,residue,inf_eq_left.mpr bot_le,Nat.sub_self];exact Nat.zero_le _
  | @insert i s hi ih =>
    rw [sup_insert,growing,card_insert_of_notMem hi,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun a ha => hc _ (mem_insert_of_mem ha)))
      ((suppressed le_sup_left _).trans (hc i (mem_insert_self ..)))

lemma buffer (F T P : Submodule K V) : residue F P ≤ residue F T + residue T P := by
  apply le_trans (res_le F (show P ≤ P ⊔ T from le_sup_left))
  rw [growing]
  exact Nat.add_le_add le_rfl (suppressed le_sup_right _)

/-- If every subcollection has at most an affine amount of projected width,
the whole family is covered up to twice the marginal cost. -/
theorem compress (hp : ∀ t ⊆ s, residue F (t.sup X)*a ≤ E + t.card*d) :
    ∃ T : Submodule K V, F ≤ T ∧ residue F T*a ≤ 2*E ∧
      ∀ i ∈ s, residue T (X i)*a ≤ 2*d := by
  let U := s.powerset.filter fun t => 2*(t.card*d) ≤ residue F (t.sup X)*a
  have h₀ : ∅ ∈ U := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image U card ⟨∅,h₀⟩
  have h₁ := (mem_filter.mp ht).2
  have h₂ := mem_powerset.mp (mem_filter.mp ht).1
  have h₃ := hp t h₂
  refine ⟨F ⊔ t.sup X,le_sup_left,?_,?_⟩
  · rw [sup_comm,growing]
    have h₄ : residue (F ⊔ F) (t.sup X) = residue F (t.sup X) := by rw [sup_idem]
    have h₅ : residue F F = 0 := by rw [residue,inf_idem,Nat.sub_self]
    rw [h₄,h₅,zero_add]
    omega
  intro i hi
  by_contra! he
  have h₄ : i ∉ t := by
    intro hh
    have ha : X i ≤ F ⊔ t.sup X := (le_sup hh).trans le_sup_right
    unfold residue at he
    rw [inf_eq_left.mpr ha,Nat.sub_self,zero_mul] at he
    omega
  have hu : insert i t ∈ U := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hi h₂),?_⟩
    rw [sup_insert,growing,card_insert_of_notMem h₄,Nat.succ_mul t.card,Nat.add_mul (residue F (t.sup X))]
    omega
  have hc := hmax _ hu
  rw [card_insert_of_notMem h₄] at hc
  omega


end SecondTransition
end
