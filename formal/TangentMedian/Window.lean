import TangentMedian.Height

/-! Stay a small distance from either endpoint. -/
noncomputable section
namespace TangentMedian
open Set

structure Window (D u t : ℝ) : Prop where
  local_defect : 1-D ≤ 1/18
  total : D ≤ 1
  pivot : u ∈ Icc 0 D
  lo : 6*(1-D) ≤ t
  hi : 6*(1-D) ≤ D-t
  clamped : t < u → D-t = 6*(1-D)
  other : u < t → t = 6*(1-D)

variable {D u t s : ℝ} {f : ℝ → ℝ}

lemma window_exists (h : 1-D ≤ 1/18) (h₁ : D ≤ 1) (hu : u ∈ Icc 0 D) :
    ∃ t, Window D u t := by
  let c := 6*(1-D)
  refine ⟨max c (min u (D-c)),h,h₁,hu,le_max_left ..,?_,?_,?_⟩
  · have he : max c (min u (D-c)) ≤ D-c :=
      max_le (show c ≤ D-c by unfold c; linarith) (min_le_right ..)
    exact le_sub_comm.mp he
  · intro hh
    have ha : D-c < u := by
      rcases lt_or_ge (D-c) u with hz | hz
      · exact hz
      rw [min_eq_left hz] at hh
      exact False.elim ((not_le.mpr hh) (le_max_right ..))
    rw [min_eq_right ha.le,max_eq_right (show c ≤ D-c by unfold c;linarith),sub_sub_cancel]
  · intro hh
    exact max_eq_left (le_of_lt ((min_le_left u (D-c)).trans_lt
      ((lt_max_iff.mp hh).resolve_right (not_lt.mpr (min_le_left ..)))))

lemma Window.flip (W : Window D u t) : Window D (D-u) (D-t) := by
  refine ⟨W.local_defect,W.total,reflected W.pivot,W.hi,?_,?_,?_⟩
  · simpa using W.lo
  · intro h
    rw [sub_sub_cancel]
    exact W.other (by linarith)
  · intro h
    exact W.clamped (by linarith)

lemma Window.mem (W : Window D u t) : t ∈ Icc 0 D :=
  ⟨by linarith [W.lo,W.total],by linarith [W.hi,W.total]⟩

lemma Window.forward (W : Window D u t) (R : Rail D f) (F : Foot D f s) (hD : f D ≤ D)
    (hs : s ≤ t) : f t ≤ t+(1-D)/3 := by
  apply F.one_side R hD W.mem hs (by linarith [W.lo,W.total]) (by linarith [W.total])
  nlinarith only [mul_le_mul_of_nonneg_right W.lo (sub_nonneg.mpr W.total)]

lemma Window.backward (W : Window D u t) (R : Rail D f) (F : Foot D f s) (hD : f 0 ≤ D)
    (hs : t ≤ s) : f t ≤ D-t+(1-D)/3 := by
  have h := W.flip.forward R.flip F.flip (by simpa) (sub_le_sub_left hs D)
  simpa using h

lemma Window.left (W : Window D u t) (R : Rail D f) (F : Foot D f s)
    (hD : f 0 ≤ D ∧ f D ≤ D) (hs : s ≤ u) : f t ≤ t+(1-D)/3 := by
  rcases le_or_gt s t with h | h
  · exact W.forward R F hD.2 h
  linarith only [W.backward R F hD.1 h.le,W.clamped (h.trans_le hs),W.hi,W.lo]

lemma Window.right (W : Window D u t) (R : Rail D f) (F : Foot D f s)
    (hD : f 0 ≤ D ∧ f D ≤ D) (hs : u ≤ s) : f t ≤ D-t+(1-D)/3 := by
  rcases le_or_gt t s with h | h
  · exact W.backward R F hD.1 h
  linarith only [W.forward R F hD.2 h.le,W.other (hs.trans_lt h),W.hi,W.lo]

lemma Window.tie (W : Window D u t) (R : Rail D f) (F : Foot D f u)
    (hD : f 0 ≤ D ∧ f D ≤ D) : f t ≤ 3/2*Real.sqrt (1-D) := by
  have ha : 6*(1-D)+(1-D)/3 ≤ 3/2*Real.sqrt (1-D) := by
    have d := sub_nonneg.mpr W.total
    have h := Real.sq_sqrt d
    have hl : Real.sqrt (1-D) ≤ 9/38 := by nlinarith only [W.local_defect,h]
    nlinarith only [hl,h,Real.sqrt_nonneg (1-D)]
  rcases lt_trichotomy t u with h | h | h
  · linarith only [W.clamped h,W.backward R F hD.1 h.le,ha]
  · rw [h]; exact F.height R
  · linarith only [W.other h,W.forward R F hD.2 h.le,ha]

end TangentMedian
