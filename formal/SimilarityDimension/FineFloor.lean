import SimilarityDimension.Pieces
import SimilarityDimension.PieceEntropy
import SimilarityDimension.Increment

/-! Lower entropy bounds at deterministic depths, including moving projections. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Real
variable {Γ : Set (Submodule ℝ E)} {k : ℝ}

lemma Good.floor (X : Type*) (R : ℝ) {D : SIFS A E} (h : D.Good Γ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ Γ, ∀ n : ℕ, ∀ t : ℝ,
      0 ≤ t → t ≤ n * D.low → ∀ f : W A n → X,
      (∀ x y, f x = f y → ‖D.shadowB V x - D.shadowB V y‖ ≤ exp (-t)*R) →
      k*t-C ≤ (D.law n).H f := by
  by_cases hk : k ≤ 0
  · exact ⟨0,le_rfl,fun _ _ _ t ht _ f _ => (sub_le_self _ le_rfl).trans
      ((mul_nonpos_of_nonpos_of_nonneg hk ht).trans (H_ge _ f))⟩
  have hp := not_le.mp hk
  obtain ⟨c,B,hc,hB,hh⟩ := h
  let a := log (|R| + 1)
  have ha : 0 ≤ a := log_nonneg (by linarith [abs_nonneg R])
  let C := k*a+B+k/c+1
  have hu : 0 ≤ k/c := (div_pos hp hc).le
  refine ⟨C,by unfold C; positivity,fun V hv n t ht hn f hf => ?_⟩
  by_cases hz : k * (t-a) ≤ B
  · exact le_trans (by unfold C; linarith : k*t-C ≤ 0) (H_ge _ _)
  have hy : 0 ≤ t-a := nonneg_of_mul_nonneg_right (hB.trans (le_of_not_ge hz)) hp
  have hpiece := hh V hv n (t-a) hy (by linarith)
  rw [show B-k*(t-a) = -(k*(t-a)-B) by ring] at hpiece
  have he : exp (-t) * R ≤ exp (-(t-a)) := by
    rw [neg_sub,sub_eq_add_neg,add_comm,exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    unfold a
    rw [exp_log (by positivity)]
    linarith [le_abs_self R]
  have ha' := hpiece.restrict f (fun x y e => (hf x y e).trans he) (sub_nonneg.mpr (le_of_not_ge hz))
  have hd : (k*(t-a)-B) * exp (-c*(t-a)) ≤ k/c := by
    rw [neg_mul,exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hc]
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (c*(t-a))) hp.le,
      mul_nonneg hB hc.le]
  unfold C
  linarith

theorem depth_floor {k : ℝ} (hk : k < D.dim) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ n * D.low →
    k*t-C ≤ D.depthH t n := by
  obtain ⟨C,hC,he⟩ := (D.ambient_good hk).floor (Label E) (finrank ℝ E)
  refine ⟨C,hC,fun n t ht hn => he ⊥ (Set.mem_singleton _) n t ht hn (D.observe t) ?_⟩
  intro x y h
  simpa only [shadowB,shadow_bot] using snap_le h

end SIFS

end SimilarityDimension
