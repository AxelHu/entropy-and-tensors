import StarRatio.Selector
import StarRatio.Gain

/-! A quantitative finite-support improvement of the sharp constant. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] [Nonempty ι] in
lemma cost_triangle (x : ι → E) (m : ι → ℝ) (y : E) (hm : ∀ i, 0 < m i) (i) :
    cost x m (x i) ≤ cost x m y + (∑ j,m j)*‖x i-y‖ := by
  unfold cost
  rw [sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (hm j).le
  simpa only [dist_eq_norm,norm_sub_rev y (x i)] using dist_triangle (x j) y (x i)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] [Nonempty ι] in
lemma inverse_sum (x : ι → E) (m : ι → ℝ) (y : E) (hm : ∀ i, 0 < m i)
    (hp : ∀ i, 0 < ‖x i-y‖)
    (hh : ∀ i, cost x m y ≤ 6*(∑ j,m j)*‖x i-y‖) :
    (∑ i,m i/‖x i-y‖)*cost x m y ≤ 6*(Fintype.card ι:ℝ)*(∑ i,m i^2) := by
  have ha (i) : m i/‖x i-y‖*cost x m y ≤ m i*(6*(∑ j,m j)) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (hp i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh i) (hm i).le
  rw [sum_mul]
  refine (sum_le_sum (s:=univ) fun j _ => ha j).trans ?_
  rw [←sum_mul]
  have hx := sum_mul_sq_le_sq_mul_sq univ m (fun _ => 1)
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,card_univ] at hx
  linarith only [hx]

lemma star_effective (hd : 3 ≤ finrank ℝ E) (x : ι → E) (m : ι → ℝ)
    (y : E) (hm : ∀ i, 0 < m i) {D L : ℕ} (hD : finrank ℝ E=D+1)
    (hl : 2*Fintype.card ι ≤ L^D)
    {e : ℝ} (he : 0 < e) (hb : e ≤ 1/16) (hh : ((D:ℝ)+1)*L^2*e^2 ≤ 1/4) :
    ∃ i, cost x m (x i) ≤ (chord E-e/(384*Fintype.card ι))*cost x m y := by
  have hn : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos (α:=ι)
  have hn' : 0 < (Fintype.card ι:ℝ) := by linarith
  have hd' : e/(384*Fintype.card ι) ≤ 1/6 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc : 7/6 ≤ chord E-e/(384*Fintype.card ι) := by linarith [chord_min E hd]
  have hcost : 0 ≤ cost x m y :=
    sum_nonneg fun i _ => mul_nonneg (hm i).le (norm_nonneg _)
  by_contra! hc'
  have hx (i) : cost x m y < 6*(∑ j,m j)*‖x i-y‖ := by
    linarith only [cost_triangle x m y hm i,hc' i,mul_le_mul_of_nonneg_right hc hcost]
  have hy (i) : x i ≠ y := by
    intro h
    have ht := hx i
    rw [h,sub_self,norm_zero,mul_zero] at ht
    exact hcost.not_gt ht
  have hp (i) := norm_pos_iff.mpr (sub_ne_zero.mpr (hy i))
  have h₁ := selector_with hd x m y (fun i => (hm i).le) hy
    (fun u => surplus_bound u hp (fun i => (hm i).le) hD hl he hb hh)
  have h₂ := sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    mul_lt_mul_of_pos_left (hc' i) (div_pos (hm i) (hp i))
  rw [← sum_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (inverse_sum x m y hm hp (fun i => (hx i).le))
    (show 0 ≤ e/(384*Fintype.card ι) by positivity)
  rw [show e/(384*Fintype.card ι)*(6*Fintype.card ι*(∑ i,m i^2))=(∑ i,m i^2)*e/64 by
    field_simp;ring] at h₃
  linarith only [h₁,h₂,h₃]

theorem finite_gap (hd : 3 ≤ finrank ℝ E) (x : ι → E) (m : ι → ℝ)
    (y : E) (hm : ∀ i, 0 < m i) {L : ℕ} (hL : 0<L)
    (hl : 2*Fintype.card ι ≤ L^(finrank ℝ E-1)) :
    ∃ i, cost x m (x i) ≤
      (chord E-1/(6144*(finrank ℝ E:ℝ)*L*Fintype.card ι))*cost x m y := by
  let d := finrank ℝ E
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast (by unfold d;omega : 1≤d)
  have ha : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  let e := 1/(16*(d:ℝ)*L)
  have he : 0 < e := by unfold e;positivity
  have hb : e ≤ 1/16 := by
    unfold e
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hD : finrank ℝ E=(finrank ℝ E-1)+1 := by omega
  have hh : (((finrank ℝ E-1:ℕ):ℝ)+1)*L^2*e^2 ≤ 1/4 := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,← hD]
    change (d:ℝ)*L^2*e^2 ≤ 1/4
    unfold e
    field_simp
    linarith
  have hs : e/(384*Fintype.card ι) = 1/(6144*(finrank ℝ E:ℝ)*L*Fintype.card ι) := by
    unfold e d
    field_simp;norm_num
  rw [←hs]
  exact star_effective hd x m y hm hD hl he hb hh

end StarRatio
