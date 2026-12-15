import SimilarityDimension.Active

/-! Summing the near-pair correction over the entire band gives at most twice the surcharge. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real AffineOverlap
variable {Ω R I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

namespace Atlas
variable {D : Atlas Ω R I J} {s m : ℕ}

namespace Route
variable (P : D.Route s m)

open SimilarityOverlap
variable {Γ : Type*} [Fintype Γ] (ν : Law Γ) (hν : ∀ z, 0 < ν.p z)

omit [Fintype Ω] [Fintype I] [Fintype J] in
lemma absorb (B : Band) (h : B.δ = 1) (k : ℕ) :
    B.coefficient k * exp (-(64*B.t*(B.a*k:ℕ))) ≤ (1/2:ℝ)^k := by
  have hx : (k:ℝ) ≤ B.t*(B.a*k:ℕ) := by
    rw [Nat.cast_mul,←mul_assoc]
    have he := B.above
    rw [h] at he
    simpa using mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) k)
  have hn : (k:ℝ) ≤ exp k := by linarith [add_one_le_exp (k:ℝ)]
  rw [Band.coefficient,h,one_mul,mul_assoc,←exp_add]
  refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans ?_
  rw [←exp_add]
  refine (exp_le_exp.mpr (show _ ≤ -(k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k])).trans ?_
  rw [exp_neg,one_div,inv_pow]
  refine (inv_le_inv₀ (exp_pos _) (by positivity)).mpr ?_
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  simpa [←exp_nat_mul] using pow_le_pow_left₀ (by norm_num) he k

lemma total_close (B : Band) (h : B.δ = 1) (t : ℕ) :
    (∑ k ∈ B.levels, B.coefficient k *
      B.pairs (P.tree ν hν) (P.stages t) (P.close B.t) k) ≤
        2 * ∑ j ∈ range t, P.receipt j := by
  have hn := sum_nonneg (s:=range t) (fun j _ => P.receipt_nn j)
  refine (sum_le_sum fun k _ =>
    (mul_le_mul_of_nonneg_left (P.close_bound ν hν B t k) (B.coefficient_nn k)).trans
      ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (absorb B h k) hn))).trans ?_
  rw [←sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hn
  refine (sum_le_sum_of_subset_of_nonneg (t:=range (B.hi+1))
    (fun _ hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
    (fun _ _ _ => by positivity)).trans ?_
  have hg := geom_sum_mul (1/2:ℝ) (B.hi+1)
  linarith [show (0:ℝ) ≤ (1/2:ℝ)^(B.hi+1) by positivity]

end Route
end Atlas

end SimilarityDimension
