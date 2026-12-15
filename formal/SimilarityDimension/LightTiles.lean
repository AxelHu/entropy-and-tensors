import SimilarityDimension.QuotientTiles
import DiagonalDimension.Mass

/-! Upper local exponent from a typical quotient label list. -/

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

open Metric MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E]

open Real

open Submodule
variable (V : Submodule ℝ E) (h : D.Stable V)

lemma not_touched (U : Finset (W (W A m) n)) (S : Set E)
    (hh : ∀ x ∈ U, ∀ z ∈ S, z ∉ D.tube (D.dur x) (D.chain x)) :
    D.measure.real S ≤ lost (words (D.law m) n) U := by
  refine (D.coupling (n*m) S).trans ?_
  rw [←D.chain_law m n (D.touches S)]
  let μ := words (D.law m) n
  have hi : lost μ U = mean μ (fun x => mark (x ∉ U)) := by
    rw [lost_eq]
    rw [mass, show Uᶜ = univ.filter (fun x => x ∉ U) by ext; simp, sum_filter]
    simp [mean,mark]
  rw [hi]
  refine mean_mono _ fun x => ?_
  by_cases hx : x ∈ U
  · rw [touches,if_neg]
    · exact mark_nn _
    rintro ⟨z,hz,he⟩
    exact hh x hx z hz he
  rw [mark_true hx,touches]
  split <;> simp

def stretch (D : SIFS A E) (V : Submodule ℝ E) : ℝ := 2*D.radius + finrank ℝ V+1

lemma light_tiles (U : Finset (W (W A m) n)) {r a : ℝ} (hr : 0 ≤ r)
    (hs : ((U.image (seriesKey (D.down V h).F)).card:ℝ) ≤ exp a)
    (hd : ∀ x ∈ U, r ≤ D.dur x) (t : ℝ) :
    D.measure.real {z | D.measure.real (ball z (D.stretch V * exp (-r))) < exp (-t)} ≤
      lost (words (D.law m) n) U + D.tariff V * exp (a+finrank ℝ V*r-t) := by
  let S := {z | D.measure.real (ball z (D.stretch V * exp (-r))) < exp (-t)}
  let T := U.image (D.qTag V h r)
  let B (c : Key V n) := {z | z ∈ S ∧ ∃ x ∈ U, D.qTag V h r x = c ∧
    z ∈ D.tube (D.dur x) (D.chain x)}
  let F := ⋃ c ∈ T, B c
  have ho : D.measure.real (S \ F) ≤ lost (words (D.law m) n) U := by
    refine D.not_touched U _ fun x hx z hz he => hz.2 ?_
    exact Set.mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hx,hz.1,x,hx,rfl,he⟩
  have he : D.measure.real F ≤ T.card * exp (-t) := by
    refine tiny_union D.measure T B fun c _ => ?_
    rcases (B c).eq_empty_or_nonempty with hh|⟨z,hz⟩
    · rw [hh,measureReal_empty]
      positivity
    obtain ⟨hz,x,hx,he,hz'⟩ := hz
    refine (measureReal_mono (μ:=D.measure) ?_).trans
      (show D.measure.real (ball z (D.stretch V * exp (-r))) < exp (-t) from hz).le
    rintro y ⟨_,w,hw,hw',hy⟩
    have ha := (mem_closedBall.mp hy).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (hd w hw))) (by positivity))
    have hb := (mem_closedBall.mp hz').trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (hd x hx))) (by positivity))
    have ht := D.qTag_close V h (hw'.trans he.symm)
    rw [dist_comm] at hb
    rw [←dist_eq_norm] at ht
    rw [mem_ball,stretch]
    linarith only [ha,hb,ht,exp_pos (-r),dist_triangle y (D.chain w) (D.chain x),
      dist_triangle y (D.chain x) z]
  have hi : S ⊆ S \ F ∪ F := fun _ hx => or_iff_not_imp_right.mpr fun h => ⟨hx,h⟩
  refine (measureReal_mono hi).trans ((measureReal_union_le _ _).trans (add_le_add ho ?_))
  rw [sub_eq_add_neg,exp_add,←mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right (D.qTag_count V h U hr hs) (exp_pos _).le)


end SIFS

end SimilarityDimension
