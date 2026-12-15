import SimilarityDimension.March

/-! A fixed fine cell is reachable at only a bounded number of dates. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module Real
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (X : Ω → E) (z : E) (M : ℕ)

lemma span_count {s : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (j:ℝ)-i ≤ B) :
    (s.card:ℝ) ≤ B+1 := by
  rcases s.eq_empty_or_nonempty with he | hs
  · simp [he]; linarith
  let i := s.min' hs
  have hi := s.min'_mem hs
  have hb : s ⊆ Icc i (i+⌊B⌋₊) := by
    intro j hj
    have he : i ≤ j := s.min'_le j hj
    have hh : j-i ≤ ⌊B⌋₊ := Nat.le_floor (by rw [Nat.cast_sub he];exact h i hi j hj he)
    exact mem_Icc.mpr ⟨he,by omega⟩
  have hh := card_le_card hb
  rw [Nat.card_Icc] at hh
  have he : s.card ≤ ⌊B⌋₊+1 := by omega
  exact (Nat.cast_le.mpr he).trans (by push_cast; linarith [Nat.floor_le hB])

def timesCap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) :=
  (finrank ℝ E + 2 : ℝ)/c+1

lemma tower_times {c : ℝ} (hp : 0 < c) (hz : c ≤ ‖z‖) (x y : Ω) :
    (((range M).filter (fun j => tower X z M j x y)).card:ℝ) ≤ timesCap E c := by
  refine span_count (by positivity) ?_
  intro i hi j hj hij
  obtain ⟨hi,u,hu,_,he⟩ := mem_filter.mp hi
  obtain ⟨hj,v,hv,_,hf⟩ := mem_filter.mp hj
  have h₀ := bucket_bound (he.trans hf.symm)
  have h₁ := path_bound X z M (mem_range.mp hi) hu
  have h₂ := path_bound X z M (mem_range.mp hj) hv
  have h₃ : ‖((j:ℝ)-i) • z‖ ≤ (finrank ℝ E:ℝ) + 2 := by
    rw [sub_smul,show (j:ℝ) • z - (i:ℝ) • z =
      (X u-X x-(i:ℝ) • z) - (X v-X x-(j:ℝ) • z) - (X u-X v) by abel]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    linarith
  have hn : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn] at h₃
  exact (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hz hn).trans h₃)

end SimilarityDimension
