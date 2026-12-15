import PadicOverlap.Mistakes

/-! An additive observation cannot hide a single digit change. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law

variable {Ω Y G ι : Type*} [Fintype ι] [AddCommGroup G]

def hist (F : Ω → Y) (d : ℕ → Ω → ι → G) (t : ℕ) (x : Ω) :=
  (F x, fun j : Fin t => d j x)

variable (F : Ω → Y) (d : ℕ → Ω → ι → G)

omit [Fintype ι] [AddCommGroup G] in
lemma hist_eq (t : ℕ) (x y : Ω) :
    hist F d t x = hist F d t y ↔
    F x = F y ∧ ∀ j < t, d j x = d j y := by
  simp only [hist, Prod.mk.injEq, funext_iff, Fin.forall_iff]

omit [Fintype ι] [AddCommGroup G] in
lemma hist_succ (t : ℕ) (x y : Ω) :
    hist F d (t+1) x = hist F d (t+1) y ↔
    finer (hist F d t) (d t) x = finer (hist F d t) (d t) y := by
  rw [hist_eq, finer, finer, Prod.mk.injEq, hist_eq]
  constructor
  · intro h
    exact ⟨⟨h.1, fun j hj => h.2 _ (Nat.lt_succ_of_lt hj)⟩, h.2 t (Nat.lt_succ_self t)⟩
  · rintro ⟨⟨hf, h⟩, hd⟩
    refine ⟨hf, fun j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h' | h'
    · exact h' ▸ hd
    · exact h j h'

lemma two_changes {x y : ι → G} (h : ∑ i, x i = ∑ i, y i) (hne : x ≠ y) :
    ∃ i j, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  by_contra! bad
  have he : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j := by
    exact sum_congr rfl fun j hj => bad i j (mem_erase.mp hj).1.symm hi
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ y (mem_univ i), he] at h
  exact hi (add_right_cancel h)

variable [Fintype Ω] (guess : ℕ → Ω → ι → G)

/-- Mistakes may be defined by any predictors known from the revealed history. -/
def misses (d guess : ℕ → Ω → ι → G) (t : ℕ) (i : ι) :=
  univ.filter fun x => d t x i ≠ guess t x i

lemma collision (t : ℕ)
    (sum_known : ∀ x y, hist F d t x = hist F d t y → ∑ i, d t x i = ∑ i, d t y i)
    (causal : ∀ x y, hist F d t x = hist F d t y → guess t x = guess t y) :
    DoubleError (hist F d t) (d t) (misses d guess t) := by
  intro x y hk hd
  obtain ⟨i, j, hn, hi, hj⟩ := two_changes (sum_known x y hk) hd
  have aux (v : ι) (h : d t x v ≠ d t y v) :
      x ∈ misses d guess t v ∨ y ∈ misses d guess t v := by
    simp only [misses, mem_filter, mem_univ, true_and, causal x y hk]
    by_cases h' : d t x v = guess t y v
    · exact Or.inr fun e => h (h'.trans e.symm)
    · exact Or.inl h'
  exact ⟨i, j, hn, aux i hi, aux j hj⟩

end Law

end PadicOverlap
