import StarRatio.Angular
import StarRatio.Decay
import StarRatio.Tail

/-! Uniform lower bound in sufficiently high even angular degrees. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι]

def surplus (x : ι → Shell E) (r w : ι → ℝ) (f : ℝ → ℝ) :=
  ∑ i, ∑ j, w i*w j*angular f x r i j

omit [Fintype ι] in
lemma even_cell (x : ι → Shell E) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (n : ℕ) (hn : 0 < n) (i j : ι) :
    -amp 1*mom E (2*n) ≤ angular (fun t => t^(2*n)) x r i j := by
  obtain ⟨hp,hb⟩ := q_range (hr i) (hr j)
  have hw : 0 ≤ weight (r i) (r j) := by
    have hi := hr i
    have hj := hr j
    unfold weight
    positivity
  have h₁ : weight (r i) (r j)* q (r i) (r j)^(2*n) ≤ amp 1 := by
    have h := pow_le_pow_of_le_one hp.le hb (show 1≤2*n by omega)
    rw [pow_one] at h
    exact (mul_le_mul_of_nonneg_left h hw).trans
      ((weight_amp (hr i) (hr j)).trans_le (Real.sqrt_le_sqrt (by linarith)))
  have h₂ : 0 ≤ (q (r i) (r j)*⟪(x i:E),(x j:E)⟫)^(2*n) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  rw [angular,mean_mon]
  linarith only [mul_nonneg hw h₂,mul_le_mul_of_nonneg_right h₁ (mom_nonneg E n)]

omit [Fintype ι] in
lemma even_diag (x : ι → Shell E) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (n : ℕ) (i : ι) :
    angular (fun t => t^(2*n)) x r i i = amp 1-amp 1*mom E (2*n) := by
  have h := hr i
  have he : q (r i) (r i)=1 := by unfold q;field_simp;ring
  have hw := weight_amp h h
  rw [he,mul_one] at hw
  simp only [angular,mean_mon,he,hw,real_inner_self_eq_norm_sq,norm_shell,one_pow,one_mul]
  ring

lemma even_surplus (x : ι → Shell E) {r w : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hw : ∀ i, 0 ≤ w i) (n : ℕ) (hn : 0 < n)
    (hm : 2*(Fintype.card ι:ℝ)*mom E (2*n) ≤ 1) :
    (∑ i, w i ^ 2)/2 ≤ surplus x r w (fun t => t^(2*n)) := by
  classical
  have h₁ (i j : ι) :
      (if i=j then amp 1*w i^2 else 0) - amp 1*mom E (2*n)*(w i*w j) ≤
      w i*w j*angular (fun t => t^(2*n)) x r i j := by
    by_cases h : i=j
    · subst j
      rw [if_pos rfl,even_diag x hr]
      exact le_of_eq (by ring)
    rw [if_neg h]
    linarith only [mul_le_mul_of_nonneg_left (even_cell x hr n hn i j) (mul_nonneg (hw i) (hw j))]
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h₁ i j
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,←mul_sum,
    ←sum_mul] at h
  have h₂ := sum_mul_sq_le_sq_mul_sq univ w (fun _ => 1)
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,card_univ] at h₂
  have ha : 1 ≤ amp 1 := by unfold amp;rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  have hh : 0 ≤ ∑ i, w i^2 := sum_nonneg fun i _ => sq_nonneg _
  have hk := mul_le_mul_of_nonneg_left h₂ (mom_nonneg E n)
  have h₃ : mom E (2*n)*(∑ i, w i)^2 ≤ (∑ i,w i^2)/2 := by
    linarith only [hk,mul_le_mul_of_nonneg_right hm hh]
  unfold surplus
  linarith only [h,mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans ha),
    mul_le_mul_of_nonneg_right ha hh]

end StarRatio
