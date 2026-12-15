import ToleranceClocks.Basin

/-! Changing one offset is Lipschitz. A small move into any prescribed direction is available. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace Basin
variable {p : Basin V E} {r : V → ℝ} {S T : Finset V} {x : E}

def raise (r : V → ℝ) (i : V) (b : ℝ) (j : V) :=
  if j = i then r j + b else r j

lemma raised (p : Basin V E) (r : V → ℝ) (i : V) (b : ℝ) (j : Option V) (x : E) :
    p.bill (raise r i b) j x = p.bill r j x - if j = some i then b else 0 := by
  cases j with
  | none => simp [bill]
  | some j =>
    by_cases e : j = i <;> simp [bill,raise,e]
    ring

lemma bounds (p : Basin V E) (r : V → ℝ) (S : Finset V) (i : V) {b : ℝ} (hb : 0 ≤ b) :
    p.val r S - b ≤ p.val (raise r i b) S ∧ p.val (raise r i b) S ≤ p.val r S := by
  constructor
  · apply sub_le_iff_le_add.mpr
    apply all_le (p.inside (raise r i b) S)
    intro j hj
    have he := p.term (raise r i b) hj
    rw [raised] at he
    split at he <;> linarith
  apply all_le (p.inside r S)
  intro j hj
  rw [raised]
  have he := p.term r hj
  split <;> linarith

lemma unchanged {i : V} (hi : i ∉ S) (b : ℝ) (p : Basin V E) (r : V → ℝ) :
    p.val (raise r i b) S = p.val r S := by
  have h {j : Option V} (hj : j ∈ labels S) : j ≠ some i := fun e =>
    hi (active.mp (e ▸ hj))
  apply le_antisymm
  · apply all_le (p.inside r S)
    intro j hj
    rw [raised,if_neg (h hj),sub_zero]
    exact p.term _ hj
  apply all_le (p.inside (raise r i b) S)
  intro j hj
  have he := p.term (raise r i b) hj
  rwa [raised,if_neg (h hj),sub_zero] at he

lemma small_mix (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a*c < b := by
  have hd : 0 < b + |c| + 1 := by positivity
  refine ⟨b / (b + |c| + 1),div_pos hb hd,(div_lt_one hd).mpr (by linarith [abs_nonneg c]),?_⟩
  rw [div_mul_eq_mul_div,(div_lt_iff₀ hd)]
  exact mul_lt_mul_of_pos_left (by linarith [le_abs_self c]) hb

end Basin

end ToleranceClocks
