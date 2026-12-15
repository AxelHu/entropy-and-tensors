import PolygonStar.Accounting

/-! A single missing diagonal is already sharp for two and three labels. -/
open Real Finset PlanarStar
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι]

lemma two : sharp 2 = 1 := by
  norm_num [sharp,phase,Real.tan_pi_div_four]

lemma three : sharp 3 ^ 2 = 4/3 := by
  have h := sharp_cot (n:=3) (by decide)
  norm_num [cot_eq_cos_div_sin,Real.sin_pi_div_six,Real.cos_pi_div_six] at h
  linarith only [congrArg (fun z : ℝ => z^2) h,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma sharp_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ sharp n := by
  by_cases h₄ : 4 ≤ n
  · exact (sharp_large h₄).le
  interval_cases n
  · exact two.ge
  · nlinarith [three,sharp_pos (n:=3) (by decide)]

lemma short {n : ℕ} (hn : 2 ≤ n) (hn' : n < 4) :
    sharp n ^ 2 = 2*(1-1/(n:ℝ)) := by
  interval_cases n
  · norm_num [two]
  · norm_num [three]

lemma edge_sq (P : Plan ι) (j : ι) : ∑ i, P.μ i * P.l j i ^ 2 = 2 := by
  have he (i : ι) : P.l j i ^ 2 = 2-2*cos (P.x i-P.x j) := by
    rw [P.l_comm,Plan.l,chord_sq]
  simp only [he,mul_sub,sum_sub_distrib,← sum_mul,P.tm,one_mul]
  simp_rw [mul_left_comm (P.μ _) 2,← mul_sum,(P.hb.translate (P.x j)).1]
  ring

lemma short_row (P : Plan ι) {n : ℕ} (hu : ∀ i, P.μ i = 1/n)
    (hn : 2 ≤ n) (hn' : n < 4) (j : ι) : P.m j ≤ sharp n := by
  let v := sharp n
  have hp : 0 < v := zero_lt_one.trans_le (sharp_ge_one hn)
  have h : P.μ j*(v*P.l j j-2)^2 ≤ ∑ i,P.μ i*(v*P.l j i-2)^2 :=
    single_le_sum (f:=fun i => P.μ i*(v*P.l j i-2)^2)
      (fun i _ => mul_nonneg (P.pm _) (sq_nonneg _)) (mem_univ j)
  have eq (i : ι) : P.μ i*(v*P.l j i-2)^2 =
      v^2*(P.μ i*P.l j i^2) - 4*v*(P.μ i*P.l j i) + P.μ i*4 := by ring
  rw [show P.l j j=0 from chord_self _,hu j,sum_congr rfl (fun i _ => eq i),
      sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←sum_mul,edge_sq,P.tm] at h
  change P.m j ≤ v
  refine le_of_mul_le_mul_left ?_ hp
  have hv : v^2 = 2*(1-1/(n:ℝ)) := short hn hn'
  unfold Plan.m
  linarith only [h,hv]

lemma short_mean (P : Plan ι) {n : ℕ} (hu : ∀ i, P.μ i = 1/n)
    (hn : 2 ≤ n) (hn' : n < 4) : P.M ≤ sharp n := by
  calc P.M ≤ ∑ j,P.ν j*sharp n :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (short_row P hu hn hn' j) (P.pn j)
  _ = _ := by rw [← sum_mul,P.tn,one_mul]

end PolygonStar
