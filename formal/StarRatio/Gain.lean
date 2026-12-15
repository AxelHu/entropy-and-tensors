import StarRatio.Even

/-! Test the polynomial cone at one, two and zero steps of a
short radial semigroup to obtain a quantitative discrepancy. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι]

lemma surplus_test (x : ι → Shell E) {r w : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hw : ∀ i, 0 ≤ w i) {D L : ℕ} (hd : finrank ℝ E=D+1)
    (hl : 2*Fintype.card ι ≤ L^D)
    {z : ℝ} (hz : 0 ≤ z) (hb : z ≤ 1) (hh : ((D:ℝ)+1)*L^2*(1-z) ≤ 1/4)
    {f : ℝ → ℝ} (hf : Cone f) :
    ((∑ i, w i^2)/8)*probe z f ≤ surplus x r w f := by
  induction hf with
  | zero => simp [surplus,probe,angular,mean_zero]
  | mon n =>
    have hpos : 0 ≤ surplus x r w (fun t => t^(n+1)) := angular_monomial x hr n w
    rcases Nat.even_or_odd (n+1) with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [← two_mul] at hk
      rw [hk] at hpos ⊢
      by_cases hc : (D+1)*L^2 ≤ 2*k
      · have hp := even_surplus x hr hw k (by omega) (moment_small E hd hl hc)
        linarith only [hp,mul_le_mul_of_nonneg_left (probe_bound hz hb k)
          (show 0 ≤ (∑ i,w i^2)/8 by positivity)]
      · have hu : (2:ℝ)*k ≤ ((D:ℝ)+1)*L^2 := by exact_mod_cast (le_of_not_ge hc)
        have hn := (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hb)).trans hh
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (probe_small hz hb hn)).trans hpos
    · rw [hk] at hpos ⊢
      rw [probe_odd,mul_zero]
      exact hpos
  | @add f g hf hg ih jh =>
    have h1 : probe z (fun t => f t+g t)=probe z f+probe z g := by unfold probe;ring
    have h2 (i j : ι) : angular (fun t => f t+g t) x r i j =
        angular f x r i j + angular g x r i j := by
      simp only [angular,mean_add E hf hg];ring
    simp only [h1,mul_add,surplus,h2,sum_add_distrib]
    exact add_le_add ih jh
  | @scale f c hc hf ih =>
    have h1 : probe z (fun t => c*f t)=c*probe z f := by unfold probe;ring
    have h2 (i j : ι) : w i*w j*angular (fun t => c*f t) x r i j =
        c*(w i*w j*angular f x r i j) := by
      simp only [angular,mean_scale];ring
    simp only [h1,mul_left_comm (_/_) c,surplus,h2,←mul_sum (a:=c)]
    exact mul_le_mul_of_nonneg_left ih hc

lemma surplus_bound (x : ι → Shell E) {r w : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hw : ∀ i, 0 ≤ w i) {D L : ℕ} (hd : finrank ℝ E=D+1)
    (hl : 2*Fintype.card ι ≤ L^D)
    {e : ℝ} (he : 0 < e) (hb : e ≤ 1/16) (hh : ((D:ℝ)+1)*L^2*e^2 ≤ 1/4) :
    (∑ i,w i^2)*e/64 ≤ surplus x r w saving := by
  have ht (i j) : Tendsto (fun n => angular (trunc n) x r i j)
      atTop (𝓝 (angular saving x r i j)) := by
    obtain ⟨hp,hb⟩ := q_range (hr i) (hr j)
    exact ((trunc_limit (abs_arg hp.le hb (inner_shell (x i) (x j)))).sub
      (mean_limit E hp.le hb)).const_mul _
  have h := tendsto_finset_sum (univ : Finset ι) fun i _ =>
    tendsto_finset_sum (univ : Finset ι) fun j _ => (ht i j).const_mul (w i*w j)
  have hz : 0 ≤ 1-e^2 := by nlinarith
  have hc : 1-e^2 ≤ 1 := by nlinarith [sq_nonneg e]
  have hh' : ((D:ℝ)+1)*L^2*(1-(1-e^2)) ≤ 1/4 := by rwa [sub_sub_cancel]
  have hlm := le_of_tendsto_of_tendsto
    ((probe_limit hz hc).const_mul ((∑ i,w i^2)/8)) h
    (Eventually.of_forall fun n => surplus_test x hr hw hd hl hz hc hh' (trunc_cone n))
  refine le_trans ?_ hlm
  linarith only [mul_le_mul_of_nonneg_left (probe_saving he hb)
    (show 0 ≤ (∑ i,w i^2)/8 by positivity)]

end StarRatio
