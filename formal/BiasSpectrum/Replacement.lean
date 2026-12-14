import BiasSpectrum.Slots

/-! Freeing one block can only decrease every Fourier coefficient. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical

variable {κ : Type*} [DecidableEq κ] {A : Type*} [AddCommGroup A]
  {X : κ → Type*} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type*} [∀ s, AddCommGroup (H s)]

variable {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}


omit [∀ i, AddCommGroup (X i)] [∀ s, AddCommGroup (H s)] in
private lemma match_sweep (F : ∀ s, (∀ i, X i) → H s)
    {D : Finset (Slot κ)} {s : Slot κ} (hs : s ∉ D) {i : κ} (hi : i ∈ s.val)
    (x y : (∀ i, X i) × (∀ s, H s)) :
    ∃ z, assign F (insert s D) (sweep i x z) = assign F D (sweep i x y) := by
  refine ⟨(y.1,Function.update y.2 s (F s (input i x.1 y.1))),?_⟩
  funext t
  by_cases h : t = s
  · subst t
    simp [assign,sweep,incident,hs,hi]
  · simp [assign,sweep,incident,h]

variable [Fintype κ] [∀ i, Fintype (X i)] [∀ s, Fintype (H s)]

lemma replace_one (hp : Form P) (hf : Realizes F) (χ : AddChar A ℂ)
    {D : Finset (Slot κ)} {s : Slot κ} (hs : s ∉ D) :
    bias χ (fun x => P (assign F (insert s D) x)) ≤
    bias χ (fun x => P (assign F D x)) := by
  obtain ⟨i,hi⟩ := s.property
  apply bias_compare (sweep_switch i) (hp.assign hf D i) (hp.assign hf _ i)
  intro x he
  ext y
  obtain ⟨z,hz⟩ := match_sweep F hs hi x y
  have h₀ := DFunLike.congr_fun he z
  simp only [fiber_apply,AddChar.zero_apply,hz] at h₀ ⊢
  exact h₀

lemma replace_many (hp : Form P) (hf : Realizes F) (χ : AddChar A ℂ)
    (D : Finset (Slot κ)) :
    bias χ (fun x => P (assign F D x)) ≤ bias χ (fun x => P (assemble F x)) := by
  induction D using Finset.induction_on with
  | empty =>
    have he : mean χ (fun x => P (assign F ∅ x)) = mean χ (fun x => P (assemble F x)) := by
      rw [mean,prod_mean]
      have a : ∀ x y, assign F ∅ (x,y) = assemble F x := by
        intro x y;funext s;simp [assign,assemble]
      simp only [a,Fintype.expect_const,mean]
    exact le_of_eq (congrArg norm he)
  | @insert s D hs ih => exact (replace_one hp hf χ hs).trans ih

theorem replace_all (hp : Form P) (hf : Realizes F) (χ : AddChar A ℂ) :
    bias χ P ≤ bias χ (fun x => P (assemble F x)) := by
  have he : mean χ (fun x => P (assign F Finset.univ x)) = mean χ P := by
    rw [mean,prod_mean]
    have a : ∀ x y, assign F Finset.univ (x,y) = y := by
      intro x y;funext s;simp [assign]
    simp only [a,Fintype.expect_const,mean]
  have hh := replace_many hp hf χ Finset.univ
  rw [bias,he] at hh
  exact hh

omit [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] in
theorem Form.rational [Nonempty κ] (hp : Form P) (χ : AddChar A ℂ) :
    ∃ q : ℚ, (q:ℝ) = bias χ P := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  exact bias_rational (incident_switch i) (hp i) χ

#print axioms replace_all

end
end BiasSpectrum
