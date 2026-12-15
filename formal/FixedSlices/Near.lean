import FixedSlices.Cover

/-! Existence of high-entropy, high-dimensional block approximants. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Paint
open Metric MeasureTheory
variable (D : SIFS A E) {X : Set E} {n : ℕ} {b d K : ℝ}


lemma cost (hf : Few D b) (hn : 0 < n) (hd : 0 ≤ d)
    (hc : Real.log (Fintype.card (Code A E (gap D) n)) ≤ (d-b)*D.low*n)
    (h : b < d) (hp : 0 ≤ K) :
    (∑ i : Reps D n, ediam (tile D K i) ^ d) ≤ ENNReal.ofReal ((2*K)^d) := by
  have hq : 0 ≤ (2*K)^d := Real.rpow_nonneg (by positivity) _
  suffices hs : (∑ i : Reps D n, D.L i.2.val ^ d) ≤ 1 by
    calc
      _ ≤ ∑ i : Reps D n, ENNReal.ofReal ((D.L i.2.val)^d * (2*K)^d) := by
        refine sum_le_sum fun i _ => ?_
        have hm := ENNReal.rpow_le_rpow (width D K i) hd
        rwa [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (D.Lpos _).le (by positivity)) hd,
          Real.mul_rpow (D.Lpos _).le (by positivity)] at hm
      _ ≤ _ := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          mul_nonneg (Real.rpow_nonneg (D.Lpos _).le _) hq),←sum_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hq hs)
  rw [Fintype.sum_sigma]
  refine (sum_le_sum (fun c _ => low_cost D hf hn h c)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,neg_mul,Real.exp_neg,←div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  exact (Real.log_le_iff_le_exp (by positivity)).mp hc

lemma few_nn (hf : Few D b) : 0 ≤ b := by
  letI := D.letters
  obtain ⟨x⟩ := ‹Nonempty A›
  let z : W A 1 := fun _ => x
  let c := key D (gap D) z
  obtain ⟨w,hw,_⟩ := (chosen D (gap D) c).2.2 z rfl
  have he := hf 1 one_pos c w hw
  have hr : 0 < D.ell w := lt_of_lt_of_le (by simpa using D.low_pos) (D.low_le w)
  have hh : 1 ≤ ((choose D (gap D) c).card:ℝ) :=
    by exact_mod_cast card_pos.mpr ⟨w,hw⟩
  exact nonneg_of_mul_nonneg_left ((Real.log_nonneg hh).trans he) hr

lemma too_small (hf : Few D b) (h : b < d)
    (hk : IsCompact X) (hc : X ⊆ ⋃ a, D.letter a '' X) :
    dimH X ≤ ENNReal.ofReal d := by
  obtain ⟨C,hC⟩ := hk.isBounded.exists_norm_le
  let K := |C|+(finrank ℝ E:ℝ)
  have hp : 0 ≤ K := by unfold K;positivity
  have hb (x) (hx : x ∈ X) : ‖x‖ + finrank ℝ E ≤ K :=
    add_le_add_left ((hC x hx).trans (le_abs_self C)) _
  have hd := (few_nn D hf).trans h.le
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal ((Real.exp (-D.low))^n * (2*K))) atTop
      (𝓝 0) := by simpa using ENNReal.tendsto_ofReal (D.shrink_zero.mul_const (2*K))
  rw [ENNReal.ofReal_eq_coe_nnreal hd]
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b:=ENNReal.ofReal ((2*K)^d)) ?_
  refine (Measure.hausdorffMeasure_le_liminf_sum (ι:=Reps D) d X _ hr
    (fun _ i => tile D K i) (Eventually.of_forall fun n i => ?_)
    (Eventually.of_forall (cover D hb hc))).trans ?_
  · exact (width D K i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (D.shrink _) (by positivity)))
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ),
    cheap (gap D) A E (mul_pos (sub_pos.mpr h) D.low_pos)] with n hn hh
  exact cost D hf hn hd hh.le h hp

theorem near (hk : IsCompact X) (hc : X ⊆ ⋃ a, D.letter a '' X)
    (he : ENNReal.ofReal d ≤ dimH X) : Near D d := by
  intro t ht
  have hf : ¬ Few D (d-t) := by
    intro hf
    have hm := he.trans (too_small D hf (show d-t < d-t/2 by linarith) hk hc)
    have h₀ := few_nn D hf
    linarith [(ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ d-t/2)).mp hm]
  unfold Few at hf
  push Not at hf
  obtain ⟨n,hn,c,w,hw,hsize⟩ := hf
  let s := choose D (gap D) c
  letI : Nonempty ↥s := ⟨w,hw⟩
  obtain ⟨hs,hi,_⟩ := chosen D _ c
  let p := (Encoding.base D n).pack hn w s (fun x hx => (hs x hx).trans (hs w hw).symm) hi
  have hq : (d-t)*p.length < Real.log (Fintype.card ↥s) := by
    rw [Fintype.card_coe]
    exact hsize
  exact ⟨↥s,inferInstance,p.near (n:=n) (fun _ => List.length_ofFn) hq⟩

end Paint
end FixedSlices
