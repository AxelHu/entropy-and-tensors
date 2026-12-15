import DiagonalDimension.Mass

/-! Finite coding inequality with a subprobability assigned to observed labels. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω)

lemma prob_of_pos {k : Ω → K} {z : K} (hz : 0 < prob μ k z) :
    ∃ x, 0 < μ.p x ∧ k x = z := by
  by_contra! h
  have hm : prob μ k z ≤ 0 := by
    refine sum_nonpos fun x hx => ?_
    exact le_of_not_gt (fun hp => h x hp (mem_filter.mp hx).2)
  exact hz.not_ge hm

theorem kraft (k : Ω → K) (w : K → ℝ) (hn : ∀ z, 0 ≤ w z)
    (hp : ∀ x, 0 < μ.p x → 0 < w (k x))
    (hs : (∑ z ∈ univ.image k, w z) ≤ 1) :
    μ.H k ≤ mean μ (fun x => -Real.log (w (k x))) := by
  have ht : mean μ (fun x => w (k x) / prob μ k (k x)) ≤ 1 := by
    rw [source_sum μ k (fun z => w z / prob μ k z)]
    refine le_trans (sum_le_sum fun z _ => ?_) hs
    rcases (prob_ge μ k z).eq_or_lt with hz | hz
    · simp [←hz,hn z]
    exact (mul_div_cancel₀ _ hz.ne').le
  rw [H_mean]
  have hh : mean μ (fun x => -Real.log (prob μ k (k x))) ≤
      mean μ (fun x => -Real.log (w (k x)) + w (k x) / prob μ k (k x) - 1) := by
    refine mean_le μ fun x hx => ?_
    have ha := prob_pos μ k hx
    have hb := hp x hx
    have hd := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at hd
    linarith
  rw [mean_sub,mean_add,mean_const] at hh
  linarith

theorem entropy_ceiling (k : Ω → K) {A : ℝ} (ha : 0 < A)
    (hc : ((univ.image k).card : ℝ) ≤ A) :
    μ.H k ≤ Real.log A := by
  have hn : 0 < A⁻¹ := inv_pos.mpr ha
  have hh := kraft μ k (fun _ => A⁻¹) (fun _ => hn.le) (fun _ _ => hn) (by
    rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv,div_le_iff₀ ha,one_mul]
    exact hc)
  simpa using hh

theorem entropy_floor (k : Ω → K) (R : ℝ) (hc : ∀ x, 0 < μ.p x →
    prob μ k (k x) ≤ Real.exp (-R)) : R ≤ μ.H k := by
  rw [H_mean,←mean_const μ R]
  refine mean_le μ fun x hx => ?_
  have hh := Real.log_le_log (prob_pos μ k hx) (hc x hx)
  rw [Real.log_exp] at hh
  linarith

end DiagonalDimension
