import SimilaritySlices.CheapBalls
import Mathlib.MeasureTheory.Covering.Vitali

/-! Weighted finite ball covers can be rounded without a logarithmic loss. -/
noncomputable section
namespace FixedSlices
open Filter Topology Finset MeasureTheory Metric SimilarityDimension
open scoped Classical
variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {a b R T : ℝ} {Y : Set N}


theorem weighted (z : ℕ → N) (r c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, r i ≤ R)
    (w : ℕ → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (h : ∀ y ∈ Y, T ≤ ∑ i ∈ s, w i * (if y ∈ closedBall (z i) (r i) then 1 else 0))
    (hh : ∑ i ∈ s, w i * c i < T) :
    ∃ t ⊆ s, (Y ⊆ ⋃ i ∈ t, closedBall (z i) (4*r i)) ∧ ∑ i ∈ t, c i < 1 := by
  induction s using Finset.strongInductionOn generalizing T w with
  | _ s ih =>
  have ht : 0 < T :=
    (sum_nonneg fun i hi => mul_nonneg (hw i hi).le (hc i)).trans_lt hh
  by_cases he : Y.Nonempty
  swap
  · exact ⟨∅,empty_subset _,by simp [Set.not_nonempty_iff_eq_empty.mp he],by simp⟩
  have hhit (y : N) (hy : y ∈ Y) : ∃ i ∈ s, y ∈ closedBall (z i) (r i) := by
    by_contra! hy'
    have hh' := h y hy
    have hz : (∑ i ∈ s, w i * (if y ∈ closedBall (z i) (r i) then 1 else 0)) = 0 :=
      sum_eq_zero fun i hi => by rw [if_neg (hy' i hi),mul_zero]
    exact ht.not_ge (hh'.trans_eq hz)
  obtain ⟨u,hu,hp,hhit'⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (↑s) z r R (fun i _ => hr i) 4 (by norm_num)
  let t := s.filter (· ∈ u)
  have ti (i) : i ∈ t ↔ i ∈ u :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hu h,h⟩⟩
  have ts : t ⊆ s := filter_subset _ _
  have hu' (y : N) (hy : y ∈ Y) : ∃ i ∈ t, y ∈ closedBall (z i) (4*r i) := by
    obtain ⟨a,ha,hy⟩ := hhit y hy
    obtain ⟨b,hb,hm⟩ := hhit' a ha
    exact ⟨b,(ti b).mpr hb,hm hy⟩
  by_cases hv : ∑ i ∈ t, c i < 1
  · exact ⟨t,ts,fun y hy => by simpa only [Set.mem_iUnion,exists_prop] using hu' y hy,hv⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image t w (by
    obtain ⟨y,hy⟩ := he
    obtain ⟨i,hi,_⟩ := hu' y hy
    exact ⟨i,hi⟩)
  let v (i : ℕ) := w i - if i ∈ t then w a else 0
  let l := s.filter (fun i => 0 < v i)
  have hv' (i : ℕ) (hi : i ∈ s) : 0 ≤ v i := by
    unfold v
    split_ifs with hj
    · exact sub_nonneg.mpr (hmin i hj)
    · simpa using (hw i hi).le
  have sub : l ⊂ s := filter_ssubset.mpr ⟨a,ts ha,by simp [v,ha]⟩
  have eq (f : ℕ → ℝ) :
      (∑ i ∈ l, v i * f i) = ∑ i ∈ s, w i * f i - w a * ∑ i ∈ t, f i := by
    unfold l
    rw [sum_filter_of_ne (fun i hi h => lt_of_le_of_ne (hv' i hi)
      (fun e => h (by rw [←e,zero_mul])))]
    simp only [v,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
    rw [sum_ite_mem,inter_eq_right.mpr ts,mul_sum]
  have hw' := hw a (ts ha)
  have hh' : ∑ i ∈ l, v i * c i < T-w a := by
    rw [eq]
    have hi := le_mul_of_one_le_right hw'.le (le_of_not_gt hv)
    linarith only [hh,hi]
  have h' (y : N) (hy : y ∈ Y) :
      T-w a ≤ ∑ i ∈ l, v i * (if y ∈ closedBall (z i) (r i) then 1 else 0) := by
    rw [eq]
    refine sub_le_sub (h y hy) (mul_le_of_le_one_right hw'.le ?_)
    rw [sum_boole,Nat.cast_le_one]
    refine card_le_one.mpr fun i hi j hj => by
      obtain ⟨hi,hy⟩ := mem_filter.mp hi
      obtain ⟨hj,hz⟩ := mem_filter.mp hj
      by_contra hne
      exact Set.disjoint_left.mp (hp ((ti i).mp hi) ((ti j).mp hj) hne) hy hz
  obtain ⟨j,hj,hy,hc⟩ := ih l sub v (fun _ hi => (mem_filter.mp hi).2) h' hh'
  exact ⟨j,hj.trans sub.1,hy,hc⟩

end FixedSlices
