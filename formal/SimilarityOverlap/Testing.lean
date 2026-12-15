import SimilarityOverlap.Band

/-! The deterministic schedule selected from each observed child probability. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

namespace Band
variable {Ω K Z : Type*} [Fintype Ω] (B : Band) (T : Tree Ω K) (S : Finset ℕ)
    (R : ℕ → ℕ → Ω → Ω → Prop)

def plan : Schedule T where
  span i x := if i ∈ S ∧ B.idx (T.J i x) ∈ B.levels then B.a * B.idx (T.J i x) else 0
  R := R
  step i x y h := by rw [T.J_eq h]

lemma on_iff {i : ℕ} {x : Ω} :
    0 < (B.plan T S R).span i x ↔ i ∈ S ∧ B.idx (T.J i x) ∈ B.levels := by
  simp only [plan]
  split_ifs with h
  · exact iff_of_true (Nat.mul_pos B.a_pos ((show 0 < B.lo by have := B.floor; omega).trans_le
      (mem_Icc.mp h.2).1)) h
  · simp only [h,iff_self, Nat.lt_irrefl]

def Provides (O : Ω → Z) : Prop := ∀ i ∈ S, ∀ x, B.idx (T.J i x) ∈ B.levels →
  Nonempty (T.Tests O (R i (B.a * B.idx (T.J i x))) B.t i (B.a * B.idx (T.J i x)) x)

lemma valid {O : Ω → Z} (h : B.Provides T S R O)
    {N : ℕ} (hn : ∀ i ∈ S, i + B.a * B.hi ≤ N)
    {A : ℝ} (ha : 1 ≤ A) (hb : T.b * Real.exp (-A/2) ≤ B.t) :
    (B.plan T S R).Valid O A B.t B.u N := by
  refine ⟨ha,B.t_pos,B.price,B.gap,hb,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro i _ x hi
    have he := (B.on_iff T S R).mp hi
    have hl := Nat.mul_le_mul_left B.a (mem_Icc.mp he.2).1
    simp only [plan,if_pos he]
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left B.a (mem_Icc.mp he.2).2) i).trans (hn i he.1)
  · exact B.long.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) B.price.le)
  · refine le_trans (Real.exp_le_exp.mpr ?_) B.decay
    exact mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (by omega))) B.t_pos.le
  · exact B.valid_small (T.J_nn i x) he.2
  · exact B.valid_big (T.J i x)
  · exact h i he.1 x he.2

lemma dropped {i : ℕ} (hi : i ∈ S) (x : Ω) :
    T.J i x ≤ (B.plan T S R).fee i x + Real.exp (B.δ*B.lo) * T.cost i x +
      (B.δ*B.hi) * Real.exp (-(B.δ*B.hi)) * (T.q i x)⁻¹ := by
  have hf := mul_nonneg (bit_nn (0 < (B.plan T S R).span i x)) (T.J_nn i x)
  have hc := mul_nonneg (Real.exp_pos (B.δ*B.lo)).le (T.cost_nn i x)
  have hr := mul_nonneg (mul_nonneg (zero_le_one.trans B.far) (Real.exp_pos (-(B.δ*B.hi))).le)
    (inv_nonneg.mpr (T.q_pos i x).le)
  by_cases he : B.idx (T.J i x) ∈ B.levels
  · rw [Schedule.fee,bit_yes ((B.on_iff T S R).mpr ⟨hi,he⟩),one_mul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hc) hr
  have hp : 0 ≤ (B.plan T S R).fee i x := hf
  rw [levels,mem_Icc] at he
  rcases lt_or_ge (B.idx (T.J i x)) B.lo with hh | hh
  · have hl := T.cheap ((B.low (T.J i x)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh.le) B.base.le))
    exact le_add_of_le_of_nonneg (hl.trans (le_add_of_nonneg_left hp)) hr
  have hh' : B.hi < B.idx (T.J i x) := lt_of_not_ge fun h => he ⟨hh,h⟩
  have hz := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show B.hi + 1 ≤ _ from hh')) B.base.le
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one] at hz
  exact (T.pricey B.far (by linarith [B.high (T.J_nn i x)])).trans (le_add_of_nonneg_left (add_nonneg hp hc))


end Band

end SimilarityOverlap
