import ParabolicLayers.Fibres
import DiagonalDimension.Squares
import DiagonalDimension.Hausdorff

/-! A discrete equality test for local dimension from a cover and a uniform upper mass bound. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

open DiagonalDimension
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma light_charge {ι : Type*} [Fintype ι] (c : ι → E) (r t : ℝ) (ht : 0 ≤ t)
    (h : ∀ᵐ p ∂ν, ∃ i, p ∈ ball (c i) r) :
    ν.real {p | ν.real (ball p (2*r)) < t} ≤ Fintype.card ι * t := by
  let V := univ.filter fun i => ν.real (ball (c i) r) < t
  have he : ν {p | ν.real (ball p (2*r)) < t} ≤ ν (⋃ i ∈ V, ball (c i) r) := by
    apply measure_mono_ae
    filter_upwards [h] with p hp
    obtain ⟨i,hi⟩ := hp
    intro hq
    refine Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,?_⟩,hi⟩
    refine lt_of_le_of_lt (measureReal_mono ?_) hq
    intro y hy
    apply mem_ball.mpr
    linarith [mem_ball.mp hi,mem_ball.mp hy,dist_triangle_right y p (c i)]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) he).trans
    ((measureReal_biUnion_finset_le V _).trans ?_)
  have hv := sum_le_sum (s:=V) (f:=fun i => ν.real (ball (c i) r))
    (g:=fun _ => t) fun i hi => (mem_filter.mp hi).2.le
  rw [sum_const,nsmul_eq_mul] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ V) ht)

lemma exp_mesh (n : ℕ) : Real.exp (-(n*Real.log 4)) = mesh n := by
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),mesh,one_div]

lemma low_coverage {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (c : ∀ n, ι n → E)
    {A b : ℝ} (hA : 0 < A) (hb : Real.log A < b * Real.log 4)
    (hc : ∀ n, (Fintype.card (ι n):ℝ) = A^n)
    (h : ∀ n, ∀ᵐ p ∂ν, ∃ i, p ∈ ball (c n i) (4*mesh n)) :
    ∀ᵐ p ∂ν, ∀ᶠ n : ℕ in atTop, Real.exp (-(n^2*(b * Real.log 4))) ≤
      ν.real (ball p (8 * Real.exp (-(n^2*Real.log 4)))) := by
  let E' (n : ℕ) := {p | ν.real (ball p (2*(4*mesh n))) < Real.exp (-(n*(b*Real.log 4)))}
  have hh : ∀ᵐ p ∂ν, ∀ᶠ n : ℕ in atTop, p ∉ E' (n^2) := by
    refine over_squares ν E' 0 1 _ zero_le_one (sub_neg.mpr hb) fun n _ => ?_
    refine (light_charge ν (c n) _ _ (Real.exp_pos _).le (h n)).trans_eq ?_
    rw [hc n,zero_div,zero_add,one_mul,mul_sub,sub_eq_add_neg,Real.exp_add,
      Real.exp_nat_mul,Real.exp_log hA]
  filter_upwards [hh] with p hp
  filter_upwards [hp] with n hn
  have hm := exp_mesh (n^2)
  rw [Nat.cast_pow] at hm
  rw [hm,show (8:ℝ) = 2*4 by norm_num,mul_assoc]
  simpa only [E',Set.mem_setOf,Nat.cast_pow,not_lt] using hn

omit [IsProbabilityMeasure ν] in
lemma high_coverage {A a : ℝ} (hA : 0 < A) (ha : a * Real.log 4 < Real.log A)
    (h : ∀ n p, ν.real (ball p (mesh n/16)) ≤ 1/A^n) :
    ∀ᶠ n : ℕ in atTop, ∀ p,
      ν.real (ball p (Real.exp (-(n^2*Real.log 4)))) ≤ Real.exp (-(n^2*(a*Real.log 4))) := by
  have he : Tendsto (fun n : ℕ => (n:ℝ)^2 * (Real.log A-a*Real.log 4)) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (sub_pos.mpr ha)
  filter_upwards [he.eventually (eventually_ge_atTop (2*Real.log A)),eventually_ge_atTop 2]
    with n hn ht
  intro p
  have hn' : 2 ≤ n^2 := by nlinarith
  have hm := exp_mesh (n^2)
  rw [Nat.cast_pow] at hm
  have hc : mesh (n^2) = mesh (n^2-2)/16 := by
    unfold mesh
    have he : (4:ℝ)^(n^2) = 4^(n^2-2)*16 := by
      rw [show (16:ℝ) = 4^2 by norm_num,←pow_add,Nat.sub_add_cancel hn']
    rw [he]
    ring
  rw [hm,hc]
  refine (h _ p).trans ?_
  calc
    _ = Real.exp (-(((n^2-2:ℕ):ℝ)*Real.log A)) := by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hA,one_div]
    _ ≤ _ := by
      rw [Real.exp_le_exp,Nat.cast_sub hn',Nat.cast_pow,Nat.cast_ofNat]
      linarith

theorem balance {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (c : ∀ n, ι n → E)
    {A d : ℝ} (hA : 0 < A) (he : Real.log A = d*Real.log 4)
    (hc : ∀ n, (Fintype.card (ι n):ℝ) = A^n)
    (h : ∀ n, ∀ᵐ p ∂ν, ∃ i, p ∈ ball (c n i) (4*mesh n))
    (h' : ∀ n p, ν.real (ball p (mesh n/16)) ≤ 1/A^n) :
    ∀ᵐ p ∂ν, Tendsto (localSlope ν p) (𝓝[>] 0) (𝓝 d) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have bracket (ε : ℝ) (hε : 0 < ε) : ∀ᵐ p ∂ν, ∀ᶠ r in 𝓝[>] (0:ℝ),
      d - ε < localSlope ν p r ∧ localSlope ν p r < d + ε := by
    have lo := low_coverage ν c hA (b:=d+ε/2) (by nlinarith) hc h
    have hi := high_coverage ν hA (a:=d-ε/2) (by nlinarith) h'
    filter_upwards [lo] with p hp
    refine interpolate ν p (a:=d-ε/2) (b:=d+ε/2) (K:=8) (by linarith) (by linarith)
      hl (by norm_num) ?_
    filter_upwards [hp,hi] with n hn hn'
    exact ⟨hn' p,hn⟩
  have hh := ae_all_iff.mpr (fun k : ℕ => bracket (1/((k:ℝ)+1)) (by positivity))
  filter_upwards [hh] with z hz
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    filter_upwards [hz k] with r hr
    exact lt_trans (by linarith only [hk]) hr.1
  · obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
    filter_upwards [hz k] with r hr
    exact lt_trans hr.2 (by linarith only [hk])

end ParabolicLayers
