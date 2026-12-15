import TangentMedian.Window
import TangentMedian.Median

/-! The quantitative near-balanced bound follows from two price tests:
a barycentric estimate, and testing every point of one diameter segment. -/
noncomputable section
namespace TangentMedian
open Finset
open Set (Icc)
variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {δ D H : ℝ} {f : ι → ℝ → ℝ}

def SegmentTest (a : ι → ℝ) (D H : ℝ) (f : ι → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 D, H ≤ ∑ i, a i * f i t

lemma local_price (A : Format a δ)
    (R : ∀ i, Rail D (f i)) (diam : ∀ i, f i 0 ≤ D ∧ f i D ≤ D)
    (T : SegmentTest a D H f) (small : 1-D ≤ 1/18) :
    H ≤ (1/2-δ)*(D+2*(1-D)/3)+3*δ*Real.sqrt (1-D) := by
  choose s F using fun i => (R i).foot
  obtain ⟨j,hL,hR⟩ := A.pivot s
  obtain ⟨t,W⟩ := window_exists small (R j).one (F j).1
  apply (T t W.mem).trans
  have h := A.charge (r:=fun i => f i t) hL hR
    (fun i => W.left (R i) (F i) (diam i))
    (fun i => W.right (R i) (F i) (diam i))
    (fun i e => W.tie (R i) (e ▸ F i) (diam i))
  linarith only [h]

theorem quadratic_defect (A : Format a δ)
    (R : ∀ i, Rail D (f i)) (diam : ∀ i, f i 0 ≤ D ∧ f i D ≤ D)
    (T : SegmentTest a D H f) (bary : H ≤ 1/2-(1-D)/4) :
    H ≤ 1/2-δ+18*δ^2 := by
  obtain ⟨j,_⟩ := A.pivot (fun _ => 0)
  have d := (R j).one
  rcases le_or_gt (1/18) δ with h | h
  · nlinarith only [bary,d,mul_le_mul_of_nonneg_right h A.gap]
  rcases le_or_gt (1-D) (1/18) with hl | hl
  · have hu := local_price A R diam T hl
    have hd := Real.sq_sqrt (sub_nonneg.mpr d)
    nlinarith only [hu,hd,mul_nonneg (show 0 ≤ 1/8-δ by linarith) (sub_nonneg.mpr d),
      sq_nonneg (Real.sqrt (1-D)-12*δ),sq_nonneg δ]
  · nlinarith only [bary,hl,sq_nonneg (δ-1/36)]

/-- The usual CAT(0) variance estimate and the weighted graph inequality
give the barycentric price test. Here the pair sum uses *ordered* pairs. -/
lemma bary_price (A : Format a δ) (ρ : ι → ℝ) (d : ι → ι → ℝ)
    (priced : H ≤ ∑ i, a i * ρ i)
    (variance : ∀ i, ρ i ^ 2 + (∑ j, a j * ρ j ^ 2) ≤ ∑ j, a j * d i j ^ 2)
    (nn : ∀ i j, 0 ≤ d i j) (diam : ∀ i j, d i j ≤ D)
    (graph : (∑ i, a i * ∑ j, a j * d i j) ≤ 1/2) :
    H ≤ 1/2-(1-D)/4 := by
  obtain ⟨j,_⟩ := A.pivot (fun _ => 0)
  have hD := (nn j j).trans (diam j j)
  let V := ∑ i, a i * ρ i ^ 2
  have hb : V + (∑ i, a i)*V ≤ D*(∑ i, a i * ∑ j, a j * d i j) := by
    unfold V
    rw [sum_mul,← sum_add_distrib,mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    rw [← mul_add,mul_left_comm,mul_sum]
    refine mul_le_mul_of_nonneg_left ((variance i).trans ?_) (A.nonneg i)
    refine sum_le_sum (fun r _ => ?_)
    rw [mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right (diam i r) (nn i r)]) (A.nonneg r)
  have hc : (∑ i, a i * ρ i) ≤ V+ (∑ i, a i)*(1/4) := by
    unfold V
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum (fun i _ => ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (ρ i-1/2)]) (A.nonneg i)
  rw [A.mass] at hb hc
  linarith only [hb,hc,priced,mul_le_mul_of_nonneg_left graph hD]

end TangentMedian
