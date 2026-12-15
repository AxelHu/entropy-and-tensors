import SimilarityDimension.Price

/-! Assembling linearized corrections in arbitrary order; only the number of directions enters the word-price factor. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open scoped commutatorElement
variable {δ C b : ℝ} {u v g h : Spin E} {S : Set (Spin E)}

variable {ι : Type*} {B M : ℝ}

omit [FiniteDimensional ℝ E] in
theorem pack_sum (A : ι → Op E) (s : Finset ι) (hM : 0 ≤ M)
    (h : ∀ i : ι, ∃ g ∈ H, Price S b g ∧ ‖depart g‖ ≤ M ∧ ‖depart g-A i‖ ≤ B) :
    ∃ g ∈ H, Price S (s.card*b) g ∧ ‖depart g‖ ≤ s.card*M ∧
      ‖depart g-∑ i ∈ s, A i‖ ≤ s.card*B + (s.card*M)^2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,H.one_mem,?_,by simp,by simp⟩
    simpa only [card_empty,Nat.cast_zero,zero_mul] using price_one S
  | insert i s hi ih =>
    obtain ⟨g,hg,hp,hb,he⟩ := h i
    obtain ⟨u,hu,hp',hb',he'⟩ := ih
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_insert hi]
    refine ⟨g*u,H.mul_mem hg hu,(hp.mul hp').le (by linarith),
      (depart_bound _ _).trans (by linarith only [hb,hb']),?_⟩
    refine (first_mix _ _ _ _).trans ?_
    have hq := mul_le_mul hb hb' (norm_nonneg _) hM
    linarith only [he,he',hq,sq_nonneg M,show 0 ≤ (s.card:ℝ)*M^2 by positivity]

omit [FiniteDimensional ℝ E] in
lemma net_correct {x : Spin E}
    (hu : Price S b u) (hv : Price S C v)
    (he : ‖depart u-depart (x*v⁻¹)‖ ≤ δ) :
    Price S (b+C) (u*v) ∧ dist (u*v) x ≤ δ := by
  refine ⟨hu.mul hv,?_⟩
  rw [depart_sub,←spin_dist] at he
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using
    (spin_dist_right v u (x*v⁻¹)).trans_le he

end SimilarityDimension
