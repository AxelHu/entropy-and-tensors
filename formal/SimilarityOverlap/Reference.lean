import SimilarityOverlap.Marks

/-! Probability under the entire parent is charged separately from probability inside the actual child. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

lemma tail_cost {A t : ℝ} (ha : 1 ≤ A) (ht : 0 < t) (i L : ℕ) (x : Ω) :
    4 * t * L * T.chance i x (T.tail t i L) ≤
      A * T.avg i x (T.runCost i L) + 4 * t * L * T.chance i x (T.badRun A t i L) := by
  unfold chance avg
  rw [←mean_left,←mean_left,←mean_left,←mean_add]
  refine mean_mono _ fun y => ?_
  have hc := mul_nonneg (show 0 ≤ A by linarith) (T.runCost_nn i L y)
  by_cases he : T.badRun A t i L y
  · rw [bit_yes he,mul_one]
    exact (mul_le_of_le_one_right (by positivity) (bit_cap _)).trans (le_add_of_nonneg_left hc)
  rw [bit_no he,mul_zero,add_zero]
  by_cases hh : T.tail t i L y
  · rw [bit_yes hh,mul_one]
    have hz := T.tail_surprise.mp hh
    have hb := T.goodRun_bound he
    unfold runCost
    linarith [show 0 ≤ t * L by positivity]
  rw [bit_no hh,mul_zero]
  exact hc

lemma reference_cost {A t u : ℝ} (ha : 1 ≤ A) (ht : 0 < t)
    (hb : T.b * Real.exp (-A/2) ≤ t)
    {i L : ℕ} (hL : 32 ≤ u * L)
    (x : Ω) (hj : 2*u*L ≤ T.J i x) (hJ : T.J i x ≤ t * L)
    (h : Real.exp (-(u*L)) ≤ T.chance i x (T.tail t i L)) :
    T.q i x * T.J i x ≤ Real.exp (-(u*L)) * (A * T.avg i x (T.runCost i L)) := by
  have hq : T.q i x ≤ Real.exp (-(u*L)) * Real.exp (-(u*L)) := by
    rw [←Real.exp_add,←Real.log_le_iff_le_exp (T.q_pos i x)]
    unfold J at hj
    linarith
  have hsmall : T.chance i x (T.badRun A t i L) ≤ Real.exp (-(u*L))/2 := by
    have h2 : 2 ≤ Real.exp (u*L) := by linarith [Real.add_one_le_exp (u*L)]
    refine (T.badRun_prob ha hb i L x).trans ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add, Real.exp_le_exp]
    linarith
  have htr : Real.exp (-(u*L)) * (t*L) ≤ A * T.avg i x (T.runCost i L) := by
    have hp : 0 ≤ 4 * t * L := by positivity
    linarith [T.tail_cost ha ht i L x, mul_le_mul_of_nonneg_left h hp,
      mul_le_mul_of_nonneg_left hsmall hp, show 0 ≤ t * L * Real.exp (-(u*L)) by positivity]
  refine (mul_le_mul hq hJ (T.J_nn _ _) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left htr (Real.exp_pos _).le

lemma reciprocal (i : ℕ) (x : Ω) : T.avg i x (fun y => (T.q i y)⁻¹) ≤ T.b := by
  let ν := T.cond i x
  let k := T.key (i+1)
  let S := (cell (T.key i) x).image k
  have he : T.avg i x (fun y => (T.q i y)⁻¹) =
      mean ν (fun y => (prob ν k (k y))⁻¹) :=
    T.avg_eq _ _ fun y hy => by simp only [q,share,T.stable hy,ν,k]
  rw [he,source_sum ν k (fun z => (prob ν k z)⁻¹)]
  have hf (z : K) : prob ν k z * (prob ν k z)⁻¹ ≤ if z ∈ S then (1:ℝ) else 0 := by
    rcases (prob_ge ν k z).eq_or_lt with ez | hz
    · rw [←ez,zero_mul]; split <;> norm_num
    obtain ⟨y,hy,ey⟩ := prob_of_pos ν hz
    have hin : z ∈ S := mem_image.mpr ⟨y,mem_cell.mpr (T.supp.mp hy),ey⟩
    rw [if_pos hin,mul_inv_cancel₀ hz.ne']
  refine (sum_le_sum (fun z _ => hf z)).trans ?_
  have sub : S ⊆ univ.image k := image_mono k (subset_univ _)
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (T.arity i x)

end Tree

end SimilarityOverlap
