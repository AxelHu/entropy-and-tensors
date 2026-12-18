import PlaneDiameter.CompactLaw
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Strict negative type for genuine compactly supported probabilities.
The line cuts below are applied to every projection, as in the paper. -/
noncomputable section
namespace PlaneDiameter.UniqueLaw
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology RealInnerProductSpace ENNReal

def cut (x t : ℝ) : ℝ := (Iic t).indicator (fun _ => 1) x

theorem cut_measurable : Measurable (fun u : ℝ × ℝ => cut u.1 u.2) := by
  change Measurable (({u : ℝ × ℝ | u.1 ≤ u.2} : Set (ℝ × ℝ)).indicator (fun _ => 1))
  exact measurable_const.indicator (isClosed_le continuous_fst continuous_snd).measurableSet

theorem cut_nonneg (x t : ℝ) : 0 ≤ cut x t := by
  by_cases h : x ≤ t <;> simp [cut,h]

theorem cut_le_one (x t : ℝ) : cut x t ≤ 1 := by
  by_cases h : x ≤ t <;> simp [cut,h]

theorem sq_cut (x t : ℝ) : cut x t ^ 2 = cut x t := by
  by_cases h : x ≤ t <;> simp [cut,h]

theorem cut_sep (x y t : ℝ) :
    (cut x t - cut y t)^2 = (Ico (min x y) (max x y)).indicator (fun _ => 1) t := by
  by_cases hx : x ≤ t <;> by_cases hy : y ≤ t
  · have ht : t ∉ Ico (min x y) (max x y) := fun h => not_lt_of_ge (max_le hx hy) h.2
    norm_num [cut,hx,hy,indicator_of_notMem ht]
  · have ht : t ∈ Ico (min x y) (max x y) :=
      ⟨(min_le_left _ _).trans hx,(lt_of_not_ge hy).trans_le (le_max_right _ _)⟩
    norm_num [cut,hx,hy,indicator_of_mem ht]
  · have ht : t ∈ Ico (min x y) (max x y) :=
      ⟨(min_le_right _ _).trans hy,(lt_of_not_ge hx).trans_le (le_max_left _ _)⟩
    norm_num [cut,hx,hy,indicator_of_mem ht]
  · have ht : t ∉ Ico (min x y) (max x y) :=
      fun h => (not_le_of_gt (lt_min (lt_of_not_ge hx) (lt_of_not_ge hy))) h.1
    norm_num [cut,hx,hy,indicator_of_notMem ht]

theorem cut_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (∫ x, cut x t ∂μ) = cdf μ t := by
  rw [cdf_eq_real]
  simp [cut,integral_indicator measurableSet_Iic]

theorem cut_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun x => cut x t) μ := by
  refine Integrable.of_bound
    (cut_measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (cut_nonneg x t)]
    exact cut_le_one x t

theorem cut_dist {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (∫ t in Icc a b, (cut x t-cut y t)^2) = |x-y| := by
  have hsub : Ico (min x y) (max x y) ⊆ Icc a b := fun t ht =>
    ⟨(le_min hx.1 hy.1).trans ht.1, ht.2.le.trans (max_le hx.2 hy.2)⟩
  simp_rw [cut_sep]
  rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.mpr hsub, setIntegral_const, measureReal_def,Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max),smul_eq_mul,mul_one]
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]

theorem projected_cut (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    (∫ x, ∫ y, (cut x t-cut y t)^2 ∂ν ∂μ) =
      cdf μ t + cdf ν t - 2*cdf μ t*cdf ν t := by
  have he (x y : ℝ) : (cut x t-cut y t)^2 = cut x t + (1-2*cut x t)*cut y t := by
    rw [sub_sq,sq_cut,sq_cut]
    ring
  simp_rw [he]
  have hy (x : ℝ) : (∫ y, cut x t + (1-2*cut x t)*cut y t ∂ν) =
      cut x t + (1-2*cut x t)*cdf ν t := by
    rw [integral_add (integrable_const _) ((cut_integrable ν t).const_mul _),
      integral_const,integral_const_mul, cut_integral]
    simp
  simp_rw [hy]
  have hsplit (x : ℝ) : cut x t + (1-2*cut x t)*cdf ν t =
      (1-2*cdf ν t)*cut x t + cdf ν t := by ring
  simp_rw [hsplit]
  rw [integral_add ((cut_integrable μ t).const_mul _) (integrable_const _),
    integral_const_mul, cut_integral,integral_const]
  simp
  ring


def crossR (μ ν : Measure ℝ) : ℝ := ∫ x, ∫ y, |x-y| ∂ν ∂μ

theorem crossR_cdf (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc a b) (hν : ∀ᵐ y ∂ν, y∈Icc a b) :
    crossR μ ν = ∫ t in Icc a b, (cdf μ t + cdf ν t - 2*cdf μ t*cdf ν t) := by
  let w : Measure ℝ := volume.restrict (Icc a b)
  haveI : IsFiniteMeasure w := ⟨by simp [w,Real.volume_Icc]⟩
  let f (u : ℝ × ℝ) (t : ℝ) := (cut u.1 t-cut u.2 t)^2
  have hf : Measurable (Function.uncurry f) :=
    ((cut_measurable.comp (measurable_fst.fst.prodMk measurable_snd)).sub
      (cut_measurable.comp (measurable_fst.snd.prodMk measurable_snd))).pow_const 2
  have hbounded (u : ℝ × ℝ) (t : ℝ) : ‖f u t‖ ≤ 1 := by
    obtain ⟨x,y⟩ := u
    change ‖(cut x t-cut y t)^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (show 0 ≤ 1+(cut x t-cut y t) by linarith [cut_nonneg x t,cut_le_one y t])
      (show 0 ≤ 1-(cut x t-cut y t) by linarith [cut_nonneg y t,cut_le_one x t])]
  have hi : Integrable (Function.uncurry f) ((μ.prod ν).prod w) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => hbounded u.1 u.2)
  have hleft : crossR μ ν = ∫ u, ∫ t, f u t ∂w ∂μ.prod ν := by
    have hprod := integral_prod _ hi.integral_prod_left
    simp only [Function.uncurry] at hprod
    rw [crossR,hprod]
    exact integral_congr_ae (hμ.mono fun x hx => integral_congr_ae
      (hν.mono fun y hy => (cut_dist hx hy).symm))
  rw [hleft,integral_integral_swap hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have hm : Measurable (fun u : ℝ × ℝ => f u t) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have ht : Integrable (fun u : ℝ × ℝ => f u t) (μ.prod ν) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => hbounded u t)
  have h := integral_prod _ ht
  change (∫ u, f u t ∂μ.prod ν)=_
  rw [h]
  exact projected_cut μ ν t


/-- A continuous-from-the-right distribution is fixed by its a.e. values. -/
theorem cdf_ae_injective (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : (fun t => cdf μ t) =ᵐ[volume] (fun t => cdf ν t)) : μ = ν := by
  apply μ.eq_of_cdf ν
  ext x
  change cdf μ x = cdf ν x
  by_contra he
  let ε := |cdf μ x-cdf ν x|/4
  have hε : 0<ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (by norm_num)
  obtain ⟨dμ,hdμ,hxμ⟩ := Metric.continuousWithinAt_iff.mp ((cdf μ).right_continuous x) ε hε
  obtain ⟨dν,hdν,hxν⟩ := Metric.continuousWithinAt_iff.mp ((cdf ν).right_continuous x) ε hε
  let d := min dμ dν
  have hd : 0<d := lt_min hdμ hdν
  have hne : volume (Ioo x (x+d)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  have hp : ∀ᵐ y ∂volume.restrict (Ioo x (x+d)), cdf μ y = cdf ν y :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
    (h.mono fun _ h => fun _ => h)
  haveI : NeBot (ae (volume.restrict (Ioo x (x+d)))) := by
    rw [ae_neBot,ne_eq,← Measure.measure_univ_eq_zero,Measure.restrict_apply_univ]
    exact hne
  obtain ⟨y,hy,hyEq⟩ := ((ae_restrict_mem measurableSet_Ioo).and hp).exists
  have hdx : dist y x < d := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]
  have hL := hxμ (show y∈Ici x from hy.1.le) (hdx.trans_le (min_le_left _ _))
  have hR := hxν (show y∈Ici x from hy.1.le) (hdx.trans_le (min_le_right _ _))
  have hT := dist_triangle (cdf μ x) (cdf μ y) (cdf ν x)
  rw [← hyEq] at hR
  rw [dist_comm (cdf μ x) (cdf μ y),Real.dist_eq] at hT
  dsimp only [ε] at hL hR
  linarith [abs_pos.mpr (sub_ne_zero.mpr he)]


theorem cdf_comparison_integrable (μ ν : Measure ℝ) {a b : ℝ} :
    IntegrableOn (fun t => cdf μ t + cdf ν t - 2*cdf μ t*cdf ν t) (Icc a b) := by
  letI : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp [Real.volume_Icc]⟩
  have hm : Measurable (cdf μ) := (cdf μ).mono.measurable
  have hn : Measurable (cdf ν) := (cdf ν).mono.measurable
  refine Integrable.of_bound ((hm.add hn).sub
    ((measurable_const.mul hm).mul hn)).aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_le]
  have hprod := mul_nonneg (cdf_nonneg μ t) (cdf_nonneg ν t)
  have hprod' : cdf μ t*cdf ν t ≤ 1 :=
    mul_le_one₀ (cdf_le_one μ t) (cdf_nonneg ν t) (cdf_le_one ν t)
  constructor <;> linarith [cdf_nonneg μ t,cdf_nonneg ν t,cdf_le_one μ t,cdf_le_one ν t]

theorem cdf_discrepancy (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc a b) (hν : ∀ᵐ y ∂ν, y∈Icc a b) :
    2*crossR μ ν-crossR μ μ-crossR ν ν =
      ∫ t in Icc a b, 2*(cdf μ t-cdf ν t)^2 := by
  let w : Measure ℝ := volume.restrict (Icc a b)
  let A (t : ℝ) := cdf μ t + cdf ν t - 2*cdf μ t*cdf ν t
  let B (t : ℝ) := cdf μ t + cdf μ t - 2*cdf μ t*cdf μ t
  let C (t : ℝ) := cdf ν t + cdf ν t - 2*cdf ν t*cdf ν t
  have hA : Integrable A w := cdf_comparison_integrable μ ν
  have hB : Integrable B w := cdf_comparison_integrable μ μ
  have hC : Integrable C w := cdf_comparison_integrable ν ν
  rw [crossR_cdf μ ν hμ hν,crossR_cdf μ μ hμ hμ,crossR_cdf ν ν hν hν]
  change 2*(∫ t,A t ∂w)-(∫ t,B t ∂w)-(∫ t,C t ∂w)=_
  calc
    _ = ∫ t, (2*A t-B t)-C t ∂w := by
      have h1 := integral_sub ((hA.const_mul (2:ℝ)).sub hB) hC
      have h2 := integral_sub (hA.const_mul (2:ℝ)) hB
      simp only [Pi.sub_apply] at h1 h2
      rw [h1,h2,integral_const_mul]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp [A,B,C]; ring)

theorem cdf_eq_zero_below (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b t : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc a b) (ht : t<a) : cdf μ t=0 := by
  have h : ∀ᵐ x ∂μ, x∉Iic t := hμ.mono fun x hx hx' => not_le_of_gt ht (hx.1.trans hx')
  rw [ae_iff] at h
  rw [cdf_eq_real,measureReal_def]
  simpa using congrArg ENNReal.toReal h

theorem cdf_eq_one_above (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b t : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc a b) (ht : b≤t) : cdf μ t=1 := by
  have h : Iic t =ᵐ[μ] univ := hμ.mono fun x hx => by
    change (x ∈ Iic t) = (x ∈ univ)
    exact propext ⟨fun _ => mem_univ _,fun _ => hx.2.trans ht⟩
  rw [cdf_eq_real,measureReal_def,measure_congr h,measure_univ]
  simp

theorem crossR_eq_iff (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc a b) (hν : ∀ᵐ y ∂ν, y∈Icc a b) :
    (2*crossR μ ν-crossR μ μ-crossR ν ν=0) ↔ μ=ν := by
  constructor
  · rw [cdf_discrepancy μ ν hμ hν]
    intro h
    have hi : IntegrableOn (fun t => 2*(cdf μ t-cdf ν t)^2) (Icc a b) := by
      letI : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp [Real.volume_Icc]⟩
      have hm : Measurable (cdf μ) := (cdf μ).mono.measurable
      have hn : Measurable (cdf ν) := (cdf ν).mono.measurable
      refine Integrable.of_bound (measurable_const.mul ((hm.sub hn).pow_const 2)).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hmn : -1≤cdf μ t-cdf ν t := by linarith [cdf_nonneg μ t,cdf_le_one ν t]
      have hmx : cdf μ t-cdf ν t≤1 := by linarith [cdf_nonneg ν t,cdf_le_one μ t]
      nlinarith [mul_nonneg (show 0≤1+(cdf μ t-cdf ν t) by linarith)
        (show 0≤1-(cdf μ t-cdf ν t) by linarith)]
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => by positivity : 0 ≤ᵐ[volume.restrict (Icc a b)] _)
      hi).mp h
    apply cdf_ae_injective μ ν
    have hl := (ae_restrict_iff' measurableSet_Icc).mp he
    apply hl.mono
    intro t ht
    by_cases ha : t<a
    · exact (cdf_eq_zero_below μ hμ ha).trans (cdf_eq_zero_below ν hν ha).symm
    by_cases hb : b≤t
    · exact (cdf_eq_one_above μ hμ hb).trans (cdf_eq_one_above ν hν hb).symm
    have heq := ht ⟨le_of_not_gt ha,le_of_not_ge hb⟩
    change 2*(cdf μ t-cdf ν t)^2=0 at heq
    nlinarith
  · rintro rfl
    ring


def cross (μ ν : Measure ℂ) : ℝ := ∫ x, ∫ y, dist x y ∂ν ∂μ

def projection (v x : ℂ) : ℝ := ⟪x,v⟫

def weight (v : ℂ) := max (2-‖v‖) 0

def directionMeasure : Measure ℂ := volume.restrict (Metric.closedBall 0 2)

instance : IsFiniteMeasure directionMeasure :=
  ⟨by rw [directionMeasure,Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩

theorem projection_cross_map (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (v : ℂ) :
    crossR (μ.map (projection v)) (ν.map (projection v)) =
      ∫ x, ∫ y, |projection v x-projection v y| ∂ν ∂μ := by
  have h : Continuous (projection v) := continuous_id.inner continuous_const
  have hf : Continuous (fun p : ℝ × ℝ => |p.1-p.2|) :=
    (continuous_fst.sub continuous_snd).abs
  rw [crossR, integral_map h.measurable.aemeasurable
    hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_map h.measurable.aemeasurable
    ((continuous_const.sub continuous_id).abs.stronglyMeasurable.aestronglyMeasurable)

theorem weight_eq_zero_outside (v : ℂ) (hv : v∉Metric.closedBall 0 2) : weight v=0 := by
  unfold weight
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hv
  exact max_eq_right (by linarith)

theorem direction_distance (x y : ℂ) (c : ℝ)
    (hc : ∀ a : ℂ, (∫ v, SteinerMatching.test a v) = c*‖a‖) :
    (∫ v, weight v * |projection v x-projection v y| ∂directionMeasure) = c*dist x y := by
  rw [directionMeasure,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun v hv => by rw [weight_eq_zero_outside v hv,zero_mul]),dist_eq_norm]
  simpa only [SteinerMatching.test,projection,inner_sub_right,real_inner_comm,weight] using hc (x-y)

theorem cross_radial (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ} (hL : 0≤L) (hμ : ∀ᵐ x ∂μ, ‖x‖≤L) (hν : ∀ᵐ y ∂ν, ‖y‖≤L)
    (c : ℝ) (hc : ∀ a : ℂ, (∫ v, SteinerMatching.test a v) = c*‖a‖) :
    c*cross μ ν =
      ∫ v, weight v * crossR (μ.map (projection v)) (ν.map (projection v)) ∂directionMeasure ∧
    Integrable (fun v => weight v * crossR (μ.map (projection v)) (ν.map (projection v)))
      directionMeasure := by
  let F (u : ℂ × ℂ) (v : ℂ) := weight v * |projection v u.1-projection v u.2|
  have hm : Continuous (Function.uncurry F) := by unfold F Function.uncurry weight projection; fun_prop
  have hb : ∀ᵐ p ∂(μ.prod ν).prod directionMeasure, ‖Function.uncurry F p‖ ≤ 8*L := by
    apply (Measure.ae_prod_iff_ae_ae (hm.measurable.norm (measurableSet_Iic (a:=8*L)))).mpr
    have hp : ∀ᵐ p ∂μ.prod ν, ‖p.1‖≤L ∧ ‖p.2‖≤L :=
      (Measure.ae_prod_iff_ae_ae
        ((measurableSet_le (measurable_fst.norm) measurable_const).inter
          (measurableSet_le (measurable_snd.norm) measurable_const))).mpr
        (hμ.mono fun x hx => hν.mono fun y hy => ⟨hx,hy⟩)
    refine hp.mono fun u hu => (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono ?_
    intro v hv
    have hnv : ‖v‖≤2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hv
    have hw0 : 0≤weight v := le_max_right _ _
    have hw2 : weight v≤2 := max_le (by linarith [norm_nonneg v]) (by norm_num)
    have hx := abs_real_inner_le_norm u.1 v
    have hy := abs_real_inner_le_norm u.2 v
    have hdiff : |projection v u.1-projection v u.2| ≤ 4*L := by
      unfold projection
      refine (abs_sub _ _).trans ?_
      calc
        _ ≤ ‖u.1‖*‖v‖+‖u.2‖*‖v‖ := add_le_add hx hy
        _ ≤ L*2+L*2 := add_le_add
          (mul_le_mul hu.1 hnv (norm_nonneg _) hL)
          (mul_le_mul hu.2 hnv (norm_nonneg _) hL)
        _ = _ := by ring
    change ‖weight v * |projection v u.1-projection v u.2|‖ ≤ 8*L
    rw [Real.norm_of_nonneg (mul_nonneg hw0 (abs_nonneg _))]
    exact (mul_le_mul hw2 hdiff (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hi := Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable _ hb
  have intProd := integral_prod _ hi.integral_prod_left
  simp only [Function.uncurry] at intProd
  have hleft : c*cross μ ν = ∫ u, ∫ v, F u v ∂directionMeasure ∂μ.prod ν := by
    rw [intProd,cross,← integral_const_mul]
    simp_rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      integral_congr_ae (Filter.Eventually.of_forall fun y => (direction_distance x y c hc).symm))
  have hflip := hi.swap
  have hflip' : Integrable (fun p : ℂ × (ℂ × ℂ) => F p.2 p.1) (directionMeasure.prod (μ.prod ν)) := hflip
  have he : (fun v => ∫ u, F u v ∂μ.prod ν) =ᵐ[directionMeasure]
    (fun v => weight v * crossR (μ.map (projection v)) (ν.map (projection v))) := by
    filter_upwards [(integrable_prod_iff hflip'.aestronglyMeasurable).mp hflip' |>.1] with v hv
    have H := integral_prod _ hv
    change (∫ u, F u v ∂μ.prod ν) = _ at H
    rw [H,projection_cross_map]
    simp_rw [F,integral_const_mul]
  exact ⟨hleft.trans ((integral_integral_swap hi).trans (integral_congr_ae he)),
    hflip'.integral_prod_left.congr he⟩


theorem projection_bound (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {L : ℝ} (hL : 0≤L) (hμ : ∀ᵐ x ∂μ, ‖x‖≤L) {v : ℂ} (hv : ‖v‖≤2) :
    ∀ᵐ y ∂μ.map (projection v), y∈Icc (-2*L) (2*L) := by
  have h : Continuous (projection v) := continuous_id.inner continuous_const
  apply (ae_map_iff h.measurable.aemeasurable measurableSet_Icc).mpr
  refine hμ.mono fun x hx => ?_
  have hBound : |projection v x| ≤ 2*L := calc
    _ ≤ ‖x‖*‖v‖ := abs_real_inner_le_norm x v
    _ ≤ L*2 := mul_le_mul hx hv (norm_nonneg _) hL
    _ = _ := mul_comm _ _
  simpa only [neg_mul] using (abs_le.mp hBound)

theorem charFun_projection (μ : Measure ℂ) [IsProbabilityMeasure μ] (v : ℂ) (t : ℝ) :
    charFun (μ.map (projection v)) t = charFun μ (t • v) := by
  have h : Continuous (projection v) := continuous_id.inner continuous_const
  rw [charFun_apply_real, charFun_apply, integral_map h.measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change Complex.exp ((t:ℂ)*(⟪x,v⟫:ℝ)*Complex.I)=Complex.exp ((⟪x,t • v⟫:ℝ)*Complex.I)
  simp [Complex.real_smul]
  ring_nf

theorem projection_ae_injective (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ᵐ v ∂volume.restrict (Metric.ball (0:ℂ) 2),
      μ.map (projection v) = ν.map (projection v)) : μ=ν := by
  apply Measure.ext_of_charFun
  funext x
  let t : ℝ := 1+‖x‖
  have ht : 0<t := by dsimp [t]; positivity
  let v := t⁻¹ • x
  have hV : v ∈ Metric.ball (0:ℂ) 2 := by
    rw [Metric.mem_ball,dist_zero_right,show v=t⁻¹ • x from rfl,Complex.real_smul,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      mul_comm,← div_eq_mul_inv,div_lt_iff₀ ht]
    dsimp [t]
    linarith [norm_nonneg x]
  have htV : t • v = x := by
    change t • t⁻¹ • x = x
    rw [Complex.real_smul,Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,mul_inv_cancel₀ ht.ne',Complex.ofReal_one,one_mul]
  have hChar : (fun w => charFun μ (t • w)) =ᵐ[volume.restrict (Metric.ball 0 2)]
      (fun w => charFun ν (t • w)) :=
    h.mono fun w he => by
      change charFun μ (t • w)=charFun ν (t • w)
      rw [← charFun_projection μ w t,← charFun_projection ν w t,he]
  have hcont : Continuous (fun w : ℂ => t • w) := by
    simp_rw [Complex.real_smul]
    exact continuous_const.mul continuous_id
  have hTrue := Measure.eqOn_open_of_ae_eq hChar Metric.isOpen_ball
    ((continuous_charFun (μ:=μ)).comp hcont).continuousOn
    ((continuous_charFun (μ:=ν)).comp hcont).continuousOn hV
  change charFun μ (t • v)=charFun ν (t • v) at hTrue
  simpa only [htV] using hTrue

theorem cross_strict (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ} (hL : 0≤L) (hμ : ∀ᵐ x ∂μ, ‖x‖≤L) (hν : ∀ᵐ y ∂ν, ‖y‖≤L) :
    0≤2*cross μ ν-cross μ μ-cross ν ν ∧
    (2*cross μ ν-cross μ μ-cross ν ν=0 ↔ μ=ν) := by
  obtain ⟨c,hc,H⟩ := SteinerMatching.radial_law (E:=ℂ)
  let P (f g : Measure ℂ) (v : ℂ) := crossR (f.map (projection v)) (g.map (projection v))
  let F (v : ℂ) := weight v*(2*P μ ν v-P μ μ v-P ν ν v)
  have hrad : ∀ᵐ v ∂directionMeasure, ‖v‖≤2 :=
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun v hv => by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  have hineq : 0≤ᵐ[directionMeasure] F := hrad.mono fun v hv => by
    have h : Continuous (projection v) := continuous_id.inner continuous_const
    letI : IsProbabilityMeasure (μ.map (projection v)) := Measure.isProbabilityMeasure_map h.measurable.aemeasurable
    letI : IsProbabilityMeasure (ν.map (projection v)) := Measure.isProbabilityMeasure_map h.measurable.aemeasurable
    have H := cdf_discrepancy _ _ (projection_bound μ hL hμ hv) (projection_bound ν hL hν hv)
    exact mul_nonneg (le_max_right _ _) (H.symm ▸ integral_nonneg fun _ => by positivity)
  have hμν := cross_radial μ ν hL hμ hν c H
  have hμμ := cross_radial μ μ hL hμ hμ c H
  have hνν := cross_radial ν ν hL hν hν c H
  have eq : F = fun v => 2*(weight v*P μ ν v)-(weight v*P μ μ v)-(weight v*P ν ν v) := by
    funext v
    unfold F
    ring
  have hi : Integrable F directionMeasure :=
    eq ▸ (((hμν.2.const_mul (2:ℝ)).sub hμμ.2).sub hνν.2)
  have hs : (∫ v, F v ∂directionMeasure) = c*(2*cross μ ν-cross μ μ-cross ν ν) := by
    rw [eq]
    calc
      _ = 2*(∫ v, weight v*P μ ν v ∂directionMeasure) -
          (∫ v, weight v*P μ μ v ∂directionMeasure) -
          (∫ v, weight v*P ν ν v ∂directionMeasure) := by
        have h1 := integral_sub ((hμν.2.const_mul (2:ℝ)).sub hμμ.2) hνν.2
        have h2 := integral_sub (hμν.2.const_mul (2:ℝ)) hμμ.2
        simp only [Pi.sub_apply] at h1 h2
        rw [h1,h2,integral_const_mul]
      _ = _ := by dsimp only [P]; rw [← hμν.1,← hμμ.1,← hνν.1]; ring
  refine ⟨nonneg_of_mul_nonneg_right (hs ▸ integral_nonneg_of_ae hineq) hc, ?_⟩
  constructor
  · intro h
    have he := (integral_eq_zero_iff_of_nonneg_ae hineq hi).mp (by rw [hs,h,mul_zero])
    apply projection_ae_injective
    have he' := ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall he
    filter_upwards [he',ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hvB
    have hnv : ‖v‖ < 2 := by simpa only [Metric.mem_ball,dist_zero_right] using hvB
    have hp : 0<weight v := (sub_pos.mpr hnv).trans_le (le_max_left _ _)
    have heq : 2*P μ ν v-P μ μ v-P ν ν v=0 := by
      change weight v * _ = 0 at hv
      exact (mul_eq_zero.mp hv).resolve_left hp.ne'
    have h : Continuous (projection v) := continuous_id.inner continuous_const
    letI : IsProbabilityMeasure (μ.map (projection v)) := Measure.isProbabilityMeasure_map h.measurable.aemeasurable
    letI : IsProbabilityMeasure (ν.map (projection v)) := Measure.isProbabilityMeasure_map h.measurable.aemeasurable
    exact (crossR_eq_iff _ _ (projection_bound μ hL hμ hnv.le) (projection_bound ν hL hν hnv.le)).mp heq
  · rintro rfl
    ring


theorem compact_common_radius {X : Set ℂ} (hX : IsCompact X) :
    ∃ L : ℝ, 0≤L ∧ ∀ x∈X, ‖x‖≤L := by
  obtain ⟨L,hL⟩ := hX.isBounded.subset_closedBall (0:ℂ)
  exact ⟨max L 0,le_max_right _ _, fun x hx =>
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hL hx : ‖x‖≤L).trans
      (le_max_left _ _)⟩

theorem cross_integrable (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖≤L) (hν : ∀ᵐ y ∂ν, ‖y‖≤L) :
    Integrable (fun z : ℂ × ℂ => dist z.1 z.2) (μ.prod ν) := by
  refine Integrable.of_bound (continuous_fst.dist continuous_snd).stronglyMeasurable.aestronglyMeasurable
    (2*L) ?_
  apply (Measure.ae_prod_iff_ae_ae
    ((continuous_fst.dist continuous_snd).norm.measurable (measurableSet_Iic (a:=2*L)))).mpr
  exact hμ.mono fun x hx => hν.mono fun y hy => by
    change ‖dist x y‖ ≤ 2*L
    rw [Real.norm_of_nonneg dist_nonneg,dist_eq_norm]
    exact (norm_sub_le x y).trans (by linarith only [hx,hy])

theorem cross_comm (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖≤L) (hν : ∀ᵐ y ∂ν, ‖y‖≤L) :
    cross μ ν=cross ν μ := by
  unfold cross
  rw [integral_integral_swap (f:=fun x y : ℂ => dist x y) (cross_integrable μ ν hμ hν)]
  simp_rw [dist_comm]

def mid (μ ν : Measure ℂ) : Measure ℂ := ENNReal.ofReal (1/2) • (μ+ν)

instance (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (mid μ ν) := by
  constructor
  simp only [mid,Measure.smul_apply,Measure.add_apply,measure_univ,smul_eq_mul]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem mid_ae (μ ν : Measure ℂ) {P : ℂ → Prop}
    (hμ : ∀ᵐ x ∂μ, P x) (hν : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂mid μ ν, P x :=
  Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hμ,hν⟩) _

theorem energy_mid (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖≤L) (hν : ∀ᵐ y ∂ν, ‖y‖≤L) :
    energy (mid μ ν)=(energy μ+2*cross μ ν+energy ν)/4 := by
  let f (z : ℂ × ℂ) := dist z.1 z.2
  have h₁ : Integrable f (μ.prod μ) := cross_integrable μ μ hμ hμ
  have h₂ : Integrable f (μ.prod ν) := cross_integrable μ ν hμ hν
  have h₃ : Integrable f (ν.prod μ) := cross_integrable ν μ hν hμ
  have h₄ : Integrable f (ν.prod ν) := cross_integrable ν ν hν hν
  have hI := cross_integrable (mid μ ν) (mid μ ν) (mid_ae μ ν hμ hν) (mid_ae μ ν hμ hν)
  change ∫ x, ∫ y, dist x y ∂mid μ ν ∂mid μ ν = _
  rw [← integral_prod _ hI]
  change ∫ z, f z ∂(mid μ ν).prod (mid μ ν) = _
  rw [mid,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.prod_add,Measure.add_prod,Measure.add_prod,
    integral_smul_measure,integral_smul_measure,
    integral_add_measure (h₁.add_measure h₃) (h₂.add_measure h₄),
    integral_add_measure h₁ h₃,integral_add_measure h₂ h₄,
    integral_prod _ h₁,integral_prod _ h₂,integral_prod _ h₃,integral_prod _ h₄]
  simp only [f, ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2),smul_eq_mul]
  change (1/2:ℝ)*((1/2:ℝ)*(energy μ+cross ν μ+(cross μ ν+energy ν)))=_
  rw [cross_comm ν μ hν hμ]
  ring

/-- The charge maximizing the average distance is unique on every
nonempty compact set. This does not require the finite upper table. -/
theorem unique_maximizer {X : Set ℂ} (hX : IsCompact X) (hn : X.Nonempty) :
    ∃! μ : Measure ℂ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x∈X) ∧ energy μ=price X := by
  obtain ⟨μ,hμ,hXμ,hEμ⟩ := CompactLaw.price_attained hX hn
  refine ⟨μ,⟨hμ,hXμ,hEμ⟩,?_⟩
  rintro ν ⟨hν,hXν,hEν⟩
  letI := hμ
  letI := hν
  obtain ⟨L,hL,hLX⟩ := compact_common_radius hX
  have hm := hXμ.mono fun x hx => hLX x hx
  have hv := hXν.mono fun x hx => hLX x hx
  have hstrict := cross_strict ν μ hL hv hm
  apply hstrict.2.mp
  have hU : BddAbove (values X) := by
    refine ⟨2*L,?_⟩
    rintro _ ⟨ρlaw,hρ,hs,rfl⟩
    letI := hρ
    have hP := hs.mono fun x hx => hLX x hx
    have hpair := cross_integrable ρlaw ρlaw hP hP
    rw [energy,← integral_prod _ hpair]
    have he : (fun z : ℂ × ℂ => dist z.1 z.2) ≤ᵐ[ρlaw.prod ρlaw] (fun _ => 2*L) :=
      (Measure.ae_prod_iff_ae_ae ((continuous_fst.dist continuous_snd).measurable
        (measurableSet_Iic (a:=2*L)))).mpr (hP.mono fun x hx => hP.mono fun y hy => by
          change dist x y ≤ 2*L
          rw [dist_eq_norm]
          exact (norm_sub_le _ _).trans (by linarith))
    simpa using integral_mono_ae hpair (integrable_const (2*L)) he
  have hf := le_csSup hU ⟨mid ν μ,inferInstance,mid_ae ν μ hXν hXμ,rfl⟩
  rw [energy_mid ν μ hv hm,hEν,hEμ] at hf
  change (price X+2*cross ν μ+price X)/4 ≤ price X at hf
  change _ - energy ν - energy μ = 0
  rw [hEν,hEμ]
  have ht := hstrict.1
  change _ - energy ν - energy μ ≥ 0 at ht
  rw [hEν,hEμ] at ht
  linarith

theorem unique_reference_maximizer :
    ∃! μ : Measure ℂ,
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x∈reuleaux) ∧ energy μ=price reuleaux :=
  unique_maximizer roundness.1 ⟨vertex 0,all_corners 0⟩

/-- The equality description may name the unique reference law. -/
theorem equal_price_iff_unique_support {X : Set ℂ} (ht : Tests)
    (hX : IsCompact X) (hn : X.Nonempty) (hD : ∀ x∈X, ∀ y∈X, dist x y≤1)
    {μ : Measure ℂ} (hμ : IsProbabilityMeasure μ)
    (hμs : ∀ᵐ x ∂μ, x∈reuleaux) (hμe : energy μ=price reuleaux) :
    price X=price reuleaux ↔
      ∃ c d, aligned c d '' X ⊆ reuleaux ∧ μ.support⊆aligned c d '' X := by
  rw [CompactLaw.equal_price_iff_support ht hX hn hD]
  constructor
  · rintro ⟨c,d,hI,ν,hν,hνe,hνs⟩
    have ha : ∀ᵐ x ∂ν, x∈ν.support := ν.support_mem_ae
    have hN : ∀ᵐ x ∂ν, x∈reuleaux := ha.mono fun _ hx => hI (hνs hx)
    obtain ⟨q,_,hq⟩ := unique_reference_maximizer
    have he : ν=μ := (hq ν ⟨hν,hN,hνe⟩).trans (hq μ ⟨hμ,hμs,hμe⟩).symm
    exact ⟨c,d,hI,he ▸ hνs⟩
  · rintro ⟨c,d,hI,hS⟩
    exact ⟨c,d,hI,μ,hμ,hμe,hS⟩

/-- The canonical extremizing charge of the reference triangle. -/
def referenceLaw : Measure ℂ := Classical.choose unique_reference_maximizer

theorem referenceLaw_spec :
    IsProbabilityMeasure referenceLaw ∧ (∀ᵐ x ∂referenceLaw, x∈reuleaux) ∧
    energy referenceLaw=price reuleaux :=
  (Classical.choose_spec unique_reference_maximizer).1

theorem equal_price_iff_reference_support {X : Set ℂ} (ht : Tests)
    (hX : IsCompact X) (hn : X.Nonempty) (hD : ∀ x∈X, ∀ y∈X, dist x y≤1) :
    price X=price reuleaux ↔
      ∃ c d, aligned c d '' X ⊆ reuleaux ∧ referenceLaw.support⊆aligned c d '' X :=
  equal_price_iff_unique_support ht hX hn hD referenceLaw_spec.1
    referenceLaw_spec.2.1 referenceLaw_spec.2.2

end PlaneDiameter.UniqueLaw
