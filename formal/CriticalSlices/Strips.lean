import FixedSlices.Tubes

/-! Lift projected balls through a bounded tube, with exact loss of rank. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) {R r a : ℝ} {Y : Set E}


def sliceCover (z : E) (r : ℝ) (j : Label V) :=
  {x | shadow V x ∈ ball z r ∧ cellAt r (V.orthogonalProjection x) = j}

lemma strip_width (z : E) (hr : 0 < r) (j : Label V) :
    ediam (sliceCover V z r j) ≤ ENNReal.ofReal (((finrank ℝ V:ℝ)+2)*r) :=
  ediam_le_of_forall_dist_le fun _ hx _ hy =>
    strip_bound V hr hx.1 hy.1 (hx.2.trans hy.2.symm)

lemma strip_cost (hR : 0 ≤ R) (hr : 0 < r) (hs : r ≤ 1) (ha : 0 < a) (z : E) :
    (∑ j : ↥(strips V R r), ediam (sliceCover V z r j) ^ (a + (finrank ℝ V:ℝ))) ≤
      ENNReal.ofReal ((2*R+3)^(finrank ℝ V)*((finrank ℝ V:ℝ)+2)^(a+(finrank ℝ V:ℝ))) *
        (ENNReal.ofReal r)^a := by
  let k := finrank ℝ V
  let c := (k:ℝ)+2
  have hc : 0 < c := by unfold c; positivity
  let b := a+(k:ℝ)
  have hb : 0 < b := by unfold b;positivity
  refine le_trans (b:=∑ _j : ↥(strips V R r), ENNReal.ofReal ((c*r)^b)) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    exact (ENNReal.rpow_le_rpow (strip_width V z hr j) hb.le).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg (mul_pos hc hr).le hb.le)
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (mul_pos hc hr).le _),
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Real.mul_rpow hc.le hr.le,
    ENNReal.ofReal_rpow_of_nonneg hr.le ha.le,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hx : r^b = r^a*r^k := by rw [show b = a+k from rfl,Real.rpow_add hr,Real.rpow_natCast]
  rw [hx]
  calc
    _ = ((strips V R r).card*r^k) * (c^b*r^a) := by ring
    _ ≤ (2*R+3)^k * (c^b*r^a) := mul_le_mul_of_nonneg_right (strip_card V hR hr hs) (by positivity)
    _ = _ := by rw [←mul_assoc]

end FixedSlices
