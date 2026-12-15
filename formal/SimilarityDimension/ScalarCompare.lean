import SimilarityDimension.WeightedBlocks
import SimilarityDimension.ScalarWeight

/-! Testing fixed rotations simultaneously with scalar values by summing only over the occupied range. -/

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

variable [FiniteDimensional ℝ E]


variable (U : Hub D.K) [CompactSpace U.H]

omit [FiniteDimensional ℝ E] [CompactSpace U.H] in
lemma scalar_card (n : ℕ) :
    (univ.image (D.L (n:=n))).card ≤ (n+1)^Fintype.card A := by
  have hs : univ.image (D.L (n:=n)) ⊆ univ.image
      (fun w : A → Fin (n+1) => ∏ a, D.r a^(w a).val) := by
    refine image_subset_iff.mpr fun x _ =>
      mem_image.mpr ⟨counts x,mem_univ _,by rw [D.L_prod,prod_counts x D.r]⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

lemma pull_gap (f : Spin E → ℝ) (x : W A n) {u : Spin E} (hu : u ∈ U.H) :
    D.pull x f 1-D.pull x f u =
      D.pull x (removeH U.H f) 1-D.pull x (removeH U.H f) u := by
  have hi := U.h_normal _ (D.K.inv_mem (D.O_mem x)) _ hu
  have he := avgH_inv f hi ((D.O x)⁻¹)
  simp only [inv_inv,mul_assoc,mul_inv_cancel,mul_one] at he
  unfold pull removeH
  rw [mul_one,he]
  ring

def Compares (H : Subgroup (Spin E)) (n : ℕ) (L δ : ℝ) :=
  ∀ F : ℝ → Spin E → ℝ,
    (∀ x : W A n, StepLip L (F (D.L x))) →
    (∀ x : W A n, ∀ u, |F (D.L x) u| ≤ 1) →
    ∀ u ∈ H,
      mean (D.law n) (fun x => D.pull x (F (D.L x)) 1) ≤
      mean (D.law n) (fun x => D.pull x (F (D.L x)) u)+δ

lemma scalar_compare {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ f : Spin E → ℝ, StepLip L f → (∀ x, |f x| ≤ 1) → ∀ u : Spin E,
      mean (words (D.law b) m) (fun w =>
        |D.panels (removeH U.H f) (List.ofFn w) u|) ≤ R) :
    D.Compares U.H (m*b) L (((m*b+1:ℕ):ℝ)^Fintype.card A * (2*R)) := by
  intro F hF hb u hu
  let S := univ.image (D.L (n:=m*b))
  let a (s t : ℝ) : ℝ := if s=t then 1 else 0
  let Δ (s : ℝ) (x : W A (m*b)) := D.pull x (F s) 1-D.pull x (F s) u
  have he (x : W A (m*b)) : Δ (D.L x) x = ∑ s ∈ S, a s (D.L x)*Δ s x := by
    simp [a,ite_mul,S,mem_image_of_mem _ (mem_univ x)]
  rw [←sub_le_iff_le_add',←mean_sub]
  change mean _ (fun x => Δ (D.L x) x) ≤ _
  simp_rw [he]
  rw [mean_sum]
  refine (sum_le_card_nsmul S _ (2*R) ?_).trans ?_
  · intro s hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    let g := removeH U.H (F (D.L x))
    have ha (t : ℝ) : |a (D.L x) t| ≤ 1 := by unfold a; split <;> simp
    have hx (v : Spin E) := abs_le.mp
      (D.scalar_bound _ ha g v b m (h _ (hF x) (hb x) v))
    unfold Δ
    simp_rw [D.pull_gap U (F (D.L x)) _ hu,mul_sub]
    rw [mean_sub]
    linarith only [(hx 1).2,(hx u).1]
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast D.scalar_card (m*b)) (by positivity)

end SIFS

end SimilarityDimension
