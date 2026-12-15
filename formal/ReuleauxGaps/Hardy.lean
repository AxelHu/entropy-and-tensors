import ReuleauxGaps.Riccati

/-! Local integral formulation; no regularity at zero is required. -/
noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

variable {l c : ℝ} {f : ℝ → ℝ}

/-- The truncated min-kernel, with no improper integrals. -/
def test (f : ℝ → ℝ) (a b x : ℝ) :=
  (∫ t in a..x, f t/t) + x*(∫ t in x..b, f t/t^2)

lemma test_span {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < l)
    (hc : ContinuousOn f (Ioo 0 l)) (hp : ∀ x ∈ Ioo 0 l, 0 < f x)
    (ineq : ∀ x ∈ Icc a b, c * test f a b x ≤ f x) :
    (c-1/4)*(Real.log b - Real.log a) ≤ 1 := by
  let w := fun t => f t/t
  let v := fun t => f t/t^2
  have Hw : ContinuousOn w (Ioo 0 l) :=
    hc.div continuousOn_id (fun _ ht => ht.1.ne')
  have Hv : ContinuousOn v (Ioo 0 l) :=
    hc.div (continuousOn_id.pow 2) (fun _ ht => pow_ne_zero _ ht.1.ne')
  let A := fun x => ∫ t in a..x, w t
  let U := fun x => ∫ t in x..b, v t
  have sub : Icc a b ⊆ Ioo 0 l := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have da (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt A (w x) x := by
    refine intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable ?_)
      (Hw.stronglyMeasurableAtFilter isOpen_Ioo x (sub hx))
      (Hw.continuousAt (isOpen_Ioo.mem_nhds (sub hx)))
    rw [uIcc_of_le hx.1]
    exact Hw.mono (fun _ ht => sub ⟨ht.1,ht.2.trans hx.2⟩)
  have du (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt U (-(f x/x^2)) x := by
    refine intervalIntegral.integral_hasDerivAt_left
      (ContinuousOn.intervalIntegrable ?_)
      (Hv.stronglyMeasurableAtFilter isOpen_Ioo x (sub hx))
      (Hv.continuousAt (isOpen_Ioo.mem_nhds (sub hx)))
    rw [uIcc_of_le hx.2]
    exact Hv.mono (fun _ ht => sub ⟨hx.1.trans ht.1,ht.2⟩)
  have dg (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (test f a b) (U x) x := by
    have hE : w x + (1*U x + x*(-(f x/x^2))) = U x := by
      have ho := (sub hx).1
      dsimp [w]
      field_simp
      ring
    exact hE ▸ (da x hx).add ((hasDerivAt_id' x).mul (du x hx))
  have W (t : ℝ) (ht : t ∈ Icc a b) : 0 < w t :=
    div_pos (hp t (sub ht)) (sub ht).1
  have V (t : ℝ) (ht : t ∈ Icc a b) : 0 < v t :=
    div_pos (hp t (sub ht)) (pow_pos (sub ht).1 2)
  have pos (x : ℝ) (hx : x ∈ Icc a b) : 0 < test f a b x := by
    change 0 < A x + x*U x
    rcases hx.1.eq_or_lt with rfl | h
    · have hu : 0 < U a := intervalIntegral.integral_pos hab (Hv.mono sub)
        (fun t ht => (V t ⟨ht.1.le,ht.2⟩).le) ⟨a,left_mem_Icc.mpr hab.le,V a hx⟩
      simpa [A] using mul_pos ha hu
    · have hw : 0 < A x := intervalIntegral.integral_pos h
        (Hw.mono (fun _ ht => sub ⟨ht.1,ht.2.trans hx.2⟩))
        (fun t ht => (W t ⟨ht.1.le,ht.2.trans hx.2⟩).le)
        ⟨x,right_mem_Icc.mpr h.le,W x hx⟩
      have hu : 0 ≤ U x := intervalIntegral.integral_nonneg hx.2
        (fun t ht => (V t ⟨hx.1.trans ht.1,ht.2⟩).le)
      exact add_pos_of_pos_of_nonneg hw (mul_nonneg (sub hx).1.le hu)
  exact hardy_span ha hab.le pos dg du ineq (by simp [test,U,v]) (by simp [U])

/-- No positive continuous supersolution on any punctured interval. -/
theorem no_positive_test (hl : 0 < l) (hc : ContinuousOn f (Ioo 0 l))
    (hp : ∀ x ∈ Ioo 0 l, 0 < f x) (hcst : 1/4 < c)
    (ineq : ∀ a b, 0 < a → a < b → b < l →
        ∀ x ∈ Icc a b, c * test f a b x ≤ f x) : False := by
  let b := l/2
  let a := b / Real.exp (2/(c-1/4))
  have hd : 0 < c-1/4 := sub_pos.mpr hcst
  have hb : 0 < b := by unfold b;positivity
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := div_lt_self hb (Real.one_lt_exp_iff.mpr (by positivity))
  have hbl : b < l := by unfold b;linarith
  have h := test_span ha hab hbl hc hp (ineq a b ha hab hbl)
  rw [show a = b / Real.exp (2/(c-1/4)) from rfl,Real.log_div hb.ne' (Real.exp_pos _).ne',
      Real.log_exp,sub_sub_cancel, mul_div_cancel₀ _ hd.ne'] at h
  norm_num at h
