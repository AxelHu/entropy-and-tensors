import LayerTree.Cyclic

/-! The shortest remaining elementary length, read from rank drops.
The step fits the current length budget in every slot, even if
different slots have very different rank. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

def Short (p : ℕ) (U : ∀ i, Submodule ℤ (X i)) (e : ℕ) : Prop :=
  ∀ i n, grade p (U i) (n+1) < grade p (U i) n → e ≤ n+1

omit [Fintype ι] in
lemma Short.flat (h : Short p U e) (i : ι) (hn : n < e) :
    grade p (U i) n = dropP p (U i) := by
  induction n with
  | zero => simp [grade]
  | succ n ih =>
    have u : grade p (U i) (n+1) = grade p (U i) n :=
      le_antisymm (grade_decreases _ (Nat.le_succ _))
        (le_of_not_gt (fun l => (Nat.not_le_of_lt hn) (h _ _ l)))
    exact u.trans (ih (by omega))

omit [Fintype ι] in
lemma Short.price (h : Short p U e) (i : ι) :
    (e:ℝ)*dropP p (U i) ≤ cod p (U i) := by
  have g (n : ℕ) (hn : n ≤ e) :
      (n:ℝ)*dropP p (U i) = cod p (U i) - cod p (depth p n (U i)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ := h.flat i (show n < e by omega)
      rw [grade_eq] at h₁
      push_cast
      linarith [ih (by omega)]
  rw [g e le_rfl]
  exact sub_le_self _ (cod_nonneg _)

omit [Fintype ι] in
lemma Short.spectra (hp : p.Prime) (hX : ∀ i, Primary p (X i)) (h : Short p U e) :
    ∃ L : ι → Finset ℕ, (∀ i, Peaks p (U i) (L i)) ∧ ∀ i, ∀ l ∈ L i, e ≤ l := by
  choose L g _ _ _ using fun i => spectrum hp (hX i) (U i)
  refine ⟨fun i => (L i).filter (e ≤ ·),?_,fun i l hl => (Finset.mem_filter.mp hl).2⟩
  exact fun i n hn => Finset.mem_filter.mpr ⟨g i n hn,h i n hn⟩

omit [Fintype ι] in
lemma shortest (hp : p.Prime) (hX : ∀ i, Primary p (X i)) (U : ∀ i, Submodule ℤ (X i)) :
    (∀ i, U i = ⊤) ∨ ∃ i n, Short p U (n+1) ∧
      dropP p (depth p (n+1) (U i)) + 1 ≤ dropP p (U i) := by
  classical
  let f n := ∃ i, grade p (U i) (n+1) < grade p (U i) n
  by_cases h : ∃ n, f n
  · obtain ⟨i,hi⟩ := Nat.find_spec h
    refine Or.inr ⟨i,Nat.find h,?_,?_⟩
    · exact fun j m hm => Nat.succ_le_succ (Nat.find_min' h ⟨j,hm⟩)
    have u := grade_decreases (p:=p) (U i) (Nat.zero_le (Nat.find h))
    rw [show grade p (U i) 0 = dropP p (U i) by simp [grade]] at u
    exact (unit_drop hp (hX i) hi).trans u
  left
  intro i
  have s : Peaks p (U i) {0} := fun n hn => False.elim (h ⟨n,i,hn⟩)
  exact top_unique (fun x _ => by simpa using exhausted hp (hX i) s x)

end
end LayerTree
