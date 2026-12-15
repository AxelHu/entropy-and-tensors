import SteinerMatching.Projection

/-! Euclidean distance is of negative type. -/
noncomputable section
open Finset MeasureTheory
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1200000

lemma integrate_inequality {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a : ι → ℝ) (f : ι → ι → X → ℝ) (h : ∀ i j, Integrable (f i j) μ)
    (hn : ∀ v, (∑ i, ∑ j, a i*a j*f i j v) ≤ 0) :
    (∑ i, ∑ j, a i*a j*(∫ v, f i j v ∂μ)) ≤ 0 := by
  let g := fun i j v => a i*a j*f i j v
  have hi (i j) : Integrable (g i j) μ := (h i j).const_mul _
  have hi' (i) : Integrable (fun v => ∑ j, g i j v) μ :=
    integrable_finset_sum _ (fun j _ => hi i j)
  have he (i) : ∫ v, ∑ j, g i j v ∂μ = ∑ j, a i*a j*(∫ v, f i j v ∂μ) := by
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    simp only [g,integral_const_mul]
  have hx : (∫ v, ∑ i, ∑ j, g i j v ∂μ) ≤ 0 :=
    integral_nonpos_of_ae (Filter.Eventually.of_forall hn)
  rw [integral_finset_sum _ (fun i _ => hi' i)] at hx
  simpa only [he] using hx

def threshold (x y : ℝ) := (Set.Ioc (min x y) (max x y)).indicator (fun _ => (1:ℝ))

lemma threshold_val (x y : ℝ) : (∫ v, threshold x y v) = |x-y| := by
  unfold threshold
  rw [integral_indicator measurableSet_Ioc, setIntegral_const,
    Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr
      ((min_le_left _ _).trans (le_max_left _ _))),smul_eq_mul,mul_one]
  cases le_total x y with
  | inl h => rw [max_eq_right h,min_eq_left h,abs_of_nonpos (by linarith)]; ring
  | inr h => rw [max_eq_left h,min_eq_right h,abs_of_nonneg (by linarith)]

lemma scalar_negative (a x : ι → ℝ) (ha : ∑ i, a i = 0) :
    (∑ i, ∑ j, a i*a j*|x i-x j|) ≤ 0 := by
  simp_rw [← threshold_val]
  refine integrate_inequality volume a (fun i j => threshold (x i) (x j)) ?_ ?_
  · intro i j
    unfold threshold
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp [Real.volume_Ioc])
  intro v
  let r := fun i => if x i < v then (1:ℝ) else 0
  have he (i j : ι) : a i*a j*threshold (x i) (x j) v =
      (a i*r i)*a j+a i*(a j*r j)-2*((a i*r i)*(a j*r j)) := by
    simp only [threshold,Set.indicator,Set.mem_Ioc,min_lt_iff,le_max_iff,r]
    split_ifs <;> first | ring1 | grind
  simp only [he,sum_add_distrib,sum_sub_distrib]
  rw [← sum_mul_sum,← sum_mul_sum,ha,zero_mul,mul_zero,zero_add,zero_sub]
  have hu := congrArg (fun z : ℝ => 2*z) (sum_mul_sum univ univ
    (fun i => a i*r i) (fun j => a j*r j))
  have he' : 0 ≤ 2*((∑ i, a i*r i)*(∑ j, a j*r j)) := by nlinarith [sq_nonneg (∑ i, a i*r i)]
  dsimp only at hu
  rw [hu] at he'
  simp only [mul_sum] at he'
  exact neg_nonpos.mpr he'

lemma negative_type {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (a : ι → ℝ) (x : ι → E) (ha : ∑ i, a i = 0) :
    (∑ i, ∑ j, a i*a j*dist (x i) (x j)) ≤ 0 := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨c,hc,hv⟩ := radial_law (E:=E)
  have hn (v : E) : (∑ i, ∑ j, a i*a j*test (x i-x j) v) ≤ 0 := by
    have hu := mul_nonpos_of_nonneg_of_nonpos (le_max_right (2-‖v‖) 0)
      (scalar_negative a (fun i => ⟪v,x i⟫) ha)
    simp only [test,inner_sub_right,mul_sum] at hu ⊢
    convert hu using 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hx := integrate_inequality volume a (fun i j => test (x i-x j))
    (fun i j => test_integrable _) hn
  simp only [hv] at hx
  apply nonpos_of_mul_nonpos_right _ hc
  simp only [dist_eq_norm,mul_sum]
  convert hx using 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end SteinerMatching
