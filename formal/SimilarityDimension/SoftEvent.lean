import SimilarityDimension.Mixing

/-! From Lipschitz comparison to one-sided comparison of events under a tiny enlargement. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Metric MeasureTheory Real Filter Topology
variable {b : ℕ} {f : Spin E → ℝ} {B L δ : ℝ}


def soften (L : ℝ) (P : Spin E → Prop) (u : Spin E) :=
  ⨆ v : Spin E, mark (P v) - L * dist u v

lemma soften_le (P : Spin E → Prop) (u : Spin E) {B : ℝ}
    (h : ∀ v, mark (P v) - L * dist u v ≤ B) : soften L P u ≤ B := ciSup_le h

lemma le_soften (P : Spin E → Prop) (hL : 0 ≤ L) (u v : Spin E) :
    mark (P v) - L*dist u v ≤ soften L P u := by
  refine le_ciSup (f:=fun w => mark (P w)-L*dist u w) ?_ v
  refine ⟨1,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (sub_le_self _ (mul_nonneg hL dist_nonneg)).trans (mark_le _)

lemma mark_soft (P : Spin E → Prop) (hL : 0 ≤ L) (u : Spin E) :
    mark (P u) ≤ soften L P u := by simpa using le_soften P hL u u

lemma soft_bound (P : Spin E → Prop) (hL : 0 ≤ L) (u : Spin E) : |soften L P u| ≤ 1 := by
  rw [abs_of_nonneg ((mark_nn _).trans (mark_soft P hL u))]
  exact soften_le _ _ fun _ => (sub_le_self _ (mul_nonneg hL dist_nonneg)).trans (mark_le _)

lemma soft_lip (P : Spin E → Prop) (hL : 0 ≤ L) : StepLip L (soften L P) := by
  have h (u v : Spin E) : soften L P u ≤ L*dist u v + soften L P v := by
    refine soften_le _ _ fun w => ?_
    linarith only [le_soften P hL v w,mul_le_mul_of_nonneg_left (dist_triangle v u w) hL,
      congrArg (L*·) (dist_comm v u)]
  exact fun u v => abs_sub_le_iff.mpr ⟨by linarith only [h u v],by linarith only [h v u,congrArg (L*·) (dist_comm v u)]⟩

theorem Compares.event {H : Subgroup (Spin E)}
    (hc : D.Compares H b L δ) (hL : 0 < L) (P : ℝ → Spin E → Prop)
    (Q : W A b → Prop) {u : Spin E} (hu : u ∈ H)
    (ha : ∀ x : W A b, ∀ v, P (D.L x) v → L * dist ((D.O x)⁻¹*u) v < 1 → Q x) :
    mean (D.law b) (fun x => mark (P (D.L x) (D.O x)⁻¹)) ≤
      mean (D.law b) (fun x => mark (Q x))+δ := by
  have ht := hc (fun s => soften L (P s)) (fun _ => soft_lip _ hL.le)
    (fun _ => soft_bound _ hL.le) _ hu
  refine le_trans (mean_mono _ fun x => ?_) (ht.trans (add_le_add (mean_mono _ fun x => ?_) le_rfl))
  · rw [pull,mul_one]
    exact mark_soft _ hL.le _
  refine soften_le _ _ fun v => ?_
  by_cases h : L * dist ((D.O x)⁻¹*u) v < 1
  · exact (sub_le_self _ (mul_nonneg hL.le dist_nonneg)).trans (mark_mono fun hv => ha _ _ hv h)
  exact (sub_nonpos.mpr ((mark_le _).trans (le_of_not_gt h))).trans (mark_nn _)

end SIFS

end SimilarityDimension
