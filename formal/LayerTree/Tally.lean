import LayerTree.Peaks

/-! A strict drop costs one generator at the beginning and at least
its own length in the complete quotient. -/
namespace LayerTree
open LayerPacking Submodule BiasCompression SlidingPencil
noncomputable section
variable {p n d e a b : ℕ} {X : Type*} [AddCommGroup X] [Finite X]

open Finset

lemma grade_nat (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) (n : ℕ) :
    ∃ r : ℕ, grade p U n = r := by
  obtain ⟨a,h⟩ := integral_cod hp hX (depth p n U)
  obtain ⟨b,k⟩ := integral_cod hp hX (depth p (n+1) U)
  rw [grade_eq,h,k]
  have l : (b:ℝ) ≤ a := by
    rw [←h,←k];exact cod_anti (depth_incr U (Nat.le_succ _))
  exact ⟨a-b,(Nat.cast_sub (by exact_mod_cast l)).symm⟩

lemma unit_drop (hp : p.Prime) (hX : Primary p X) {U : Submodule ℤ X}
    (h : grade p U (n+1) < grade p U n) :
    grade p U (n+1) + 1 ≤ grade p U n := by
  obtain ⟨a,e⟩ := grade_nat hp hX U n
  obtain ⟨b,f⟩ := grade_nat hp hX U (n+1)
  rw [e,f] at h ⊢
  have h' : b < a := by exact_mod_cast h
  exact_mod_cast Nat.succ_le_of_lt h'

lemma tally (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) (a : ℕ) :
    ∃ L : Finset ℕ, (∀ n < a, grade p U (n+1) < grade p U n → n+1 ∈ L) ∧
      (∀ l ∈ L, 0 < l ∧ l ≤ a) ∧
      (L.card:ℝ) + grade p U a ≤ dropP p U ∧
      (∑ l ∈ L, (l:ℝ)) + a * grade p U a ≤ cod p U - cod p (depth p a U) := by
  induction a with
  | zero => exact ⟨∅,by simp [grade]⟩
  | succ a ih =>
    obtain ⟨L,h₁,h₂,c,b⟩ := ih
    have w := grade_eq (p:=p) U a
    by_cases h : grade p U (a+1) < grade p U a
    · have t := unit_drop hp hX h
      have ni : a+1 ∉ L := fun e => Nat.not_succ_le_self a (h₂ _ e).2
      refine ⟨insert (a+1) L,?_,?_,?_,?_⟩
      · intro n hn hn'
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|hn''
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (h₁ n hn'' hn')
      · intro l hl
        rcases mem_insert.mp hl with rfl|hl
        · exact ⟨Nat.succ_pos _,le_rfl⟩
        exact ⟨(h₂ _ hl).1,(h₂ _ hl).2.trans (Nat.le_succ _)⟩
      · rw [card_insert_of_notMem ni];push_cast;linarith
      rw [sum_insert ni];push_cast
      linarith [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (a:ℝ)+1)]
    have t := grade_decreases (p:=p) U (Nat.le_succ a)
    refine ⟨L,?_,fun i hi => ⟨(h₂ _ hi).1,(h₂ _ hi).2.trans (Nat.le_succ _)⟩,by linarith,?_⟩
    · intro n hn hn'
      exact h₁ n (by
        have f : n ≠ a := by rintro rfl;exact h hn'
        omega) hn'
    push_cast
    linarith [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (a:ℝ)+1)]

lemma spectrum (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) :
    ∃ L : Finset ℕ, Peaks p U L ∧ (L.card:ℝ) ≤ dropP p U ∧
      (∑ l ∈ L, (l:ℝ)) ≤ cod p U ∧ (∀ l ∈ L, 0 < l ∧ (l:ℝ) ≤ cod p U) := by
  obtain ⟨a,ha⟩ := integral_cod hp hX U
  obtain ⟨L,h₁,h₂,c,b⟩ := tally hp hX U a
  have t := top_depth_lt hp hX U (n:=a) (by linarith)
  have ga : grade p U a ≤ 0 := by
    rw [grade_eq,t,cod_top];linarith [cod_nonneg (p:=p) (depth p (a+1) U)]
  have g' : 0 ≤ grade p U a := drop_nonneg _
  refine ⟨L,?_,by linarith,?_,?_⟩
  · intro n hn
    apply h₁ _ _ hn
    by_contra! h
    have w := grade_decreases (p:=p) U h
    have v : 0 ≤ grade p U (n+1) := drop_nonneg _
    linarith
  · rw [t,cod_top] at b
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) g']
  intro l hl
  exact ⟨(h₂ l hl).1,ha.symm ▸ Nat.cast_le.mpr (h₂ l hl).2⟩

end
end LayerTree
