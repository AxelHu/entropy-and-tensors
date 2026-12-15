import ToleranceClocks.Move

/-! A tie separates strictly when one essential label is relaxed by any positive amount. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace Basin
variable {p : Basin V E} {r : V → ℝ} {S T : Finset V} {x : E}

lemma drop {i : V} (h : p.val r (S.erase i) < p.val r S) {b : ℝ} (hb : 0 < b) :
    p.val (raise r i b) S < p.val r S := by
  let y := p.point r (S.erase i)
  let z := p.point r S
  obtain ⟨a,ha,ha',hb'⟩ := small_mix (p.bill r (some i) y - p.val r S) hb
  have hc : 0 ≤ 1 - a := by linarith
  have hs : (1-a)+a = 1 := by ring
  apply all_lt (p.cv (show z ∈ p.X from p.inside _ _)
    (show y ∈ p.X from p.inside _ _) hc ha.le hs)
  intro j hj
  rw [raised]
  have cv := (p.bill_strict r j).convexOn.2 (Set.mem_univ z) (Set.mem_univ y) hc ha.le hs
  simp only [smul_eq_mul] at cv
  have hz : p.bill r j z ≤ p.val r S := p.term r hj
  have c := cv.trans (add_le_add_left (mul_le_mul_of_nonneg_left hz hc) _)
  by_cases e : j = some i
  · subst j
    rw [if_pos rfl]
    linarith
  rw [if_neg e,sub_zero]
  have ht : j ∈ labels (S.erase i) := by
    cases j with
    | none => exact ground _
    | some k =>
      exact active.mpr (mem_erase.mpr ⟨fun t => e (congrArg some t),active.mp hj⟩)
  have hy : p.bill r j y < p.val r S := lt_of_le_of_lt (p.term _ ht) h
  linarith [mul_lt_mul_of_pos_left hy ha]

/-- A single positive margin works for every member of a finite family. -/
lemma margin {A : Type} (I : Finset A) (f : A → ℝ) (h : ∀ i ∈ I, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ I, ε < f i := by
  rcases eq_empty_or_nonempty I with rfl | hn
  · exact ⟨1,by norm_num,by simp⟩
  obtain ⟨i,hi,hl⟩ := exists_min_image I f hn
  exact ⟨f i / 2,half_pos (h _ hi),fun j hj => lt_of_lt_of_le
    (half_lt_self (h _ hi)) (hl _ hj)⟩

end Basin

end ToleranceClocks
