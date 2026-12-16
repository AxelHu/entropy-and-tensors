import ParabolicLayers.Fibres

/-! Uniform upper mass bounds, separately before and after projection. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

lemma sum_price (n : ℕ) (S : Set Plane) (hS : MeasurableSet S) (c : ℝ)
    (h : ∀ j : Bits (n+n), ∀ k : Bits n, ∑ a : Indices n,
      μ.real (act (route j k a) ⁻¹' S) ≤ c) :
    8^n * μ.real S ≤ c := by
  have ht := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ => h j k
  unfold route at ht
  rw [split_sum n S hS] at ht
  simp only [sum_const,card_univ,card_bits,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    pow_add,Nat.cast_mul,←mul_assoc] at ht
  rw [show (2:ℝ)^n*2^n*2^n = 8^n by rw [←mul_pow,←mul_pow]; norm_num] at ht
  rw [mul_assoc] at ht
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (8:ℝ)^n)).mp ht

lemma plane_light (n : ℕ) (p : Plane) :
    μ.real (ball p (mesh n/16)) ≤ 1/8^n := by
  rw [le_div_iff₀' (by positivity)]
  refine sum_price n _ measurableSet_ball _ fun j k => ?_
  exact disjoint_sum (fun a => act (route j k a)) (fun _ => act_cont _) p (route_gap j k)

def marginal : Measure ℝ := μ.map Prod.fst

instance marginal_prob : IsProbabilityMeasure marginal :=
  Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

lemma line_light (n : ℕ) (x : ℝ) :
    marginal.real (ball x (mesh n/16)) ≤ 1/4^n := by
  let S : Set Plane := Prod.fst ⁻¹' (ball x (mesh n/16))
  have he : marginal.real (ball x (mesh n/16)) = μ.real S := by
    rw [marginal,measureReal_def,Measure.map_apply measurable_fst measurableSet_ball]
    rfl
  rw [he,le_div_iff₀' (by positivity)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^n)).mp
  rw [←mul_assoc,←mul_pow,show (2:ℝ)*4 = 8 by norm_num,mul_one]
  refine sum_price n S (measurable_fst measurableSet_ball) _ fun j k => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) (fun h _ => ?_)) ?_
  · exact disjoint_sum (fun i => Prod.fst ∘ act (route j k (i,h)))
      (fun _ => continuous_fst.comp (act_cont _)) x
      (fun i i' p hh => first_gap j k (i,h) (i',h) p hh)
  · simp

end ParabolicLayers
