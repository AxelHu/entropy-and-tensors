import SimilarityDimension.RouteTree

/-! Run and near-pair charges on the full lifted tree. -/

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

lemma pay_moving (j : ℕ) :
    mean (P.tree ν hν).μ ((P.tree ν hν).cost (2*j)) ≤ P.receipt j := by
  have ht := P.tree_expected ν hν (2*j) (P.charge j)
  rw [P.even] at ht
  refine (mean_mono _ fun x => ?_).trans_eq ht
  let T := P.tree ν hν
  rw [Tree.cost,Tree.q,Tree.share,←DiagonalDimension.indicator]
  unfold Tree.avg
  rw [←mean_const (T.cond (2*j) x) 1,←mean_sub]
  refine mean_le _ fun y hy => ?_
  have he : P.key (2*j) y.1 = P.key (2*j) x.1 := T.supp.mp hy
  rw [P.even] at he
  split
  · rw [mean_const,sub_self]
    exact (P.step j).move.nn _ _
  · rename_i hn
    change P.key (2*j+1) y.1 ≠ P.key (2*j+1) x.1 at hn
    rw [P.odd] at hn
    obtain ⟨i,_,hi⟩ := (P.step j).move.hit _ _ he.symm hn.symm
    rw [sub_zero]
    exact (premium_ge _).trans hi

lemma both_costs (t : ℕ) :
    mean (P.tree ν hν).μ ((P.tree ν hν).runCost 0 (2*t)) ≤
      (∑ j ∈ range t, P.receipt j) + ∑ j ∈ range t, P.fixedCost j := by
  unfold Tree.runCost
  rw [Nat.zero_add,Nat.Ico_zero_eq_range,mean_sum]
  induction t with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
      sum_range_succ]
    linarith [P.pay_fixed ν hν j,P.pay_moving ν hν j]

def close (t : ℝ) (i L : ℕ) (x y : Ω × Γ) : Prop :=
  P.key (i+1) x.1 ≠ P.key (i+1) y.1 ∧
  ∀ a, |amp D.X (s+i/2) x.1 a - amp D.X (s+i/2) y.1 a| ≤ exp (-(128*t*L))

lemma incident {d t : ℝ} (hd : 0 < d) (h : d ≤ exp (-(128*t))) :
    1 ≤ exp (-(64*t))*premium d := by
  have he : √d ≤ exp (-(64*t)) := sqrt_le_iff.mpr ⟨(exp_pos _).le,by
    rw [sq,←exp_add, show -(64*t) + -(64*t) = -(128*t) by ring];exact h⟩
  have hh := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (sqrt_nonneg d))
  rw [mul_inv_cancel₀ (sqrt_pos_of_pos hd).ne'] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (exp_pos _).le)

lemma near_cost (t : ℝ) (j L : ℕ) :
    mean (P.tree ν hν).μ (fun x => (P.tree ν hν).chance (2*j) x (P.close t (2*j) L x)) ≤
      exp (-(64*t*L))*P.receipt j := by
  have ht := P.tree_expected ν hν (2*j) (P.charge j)
  rw [P.even] at ht
  unfold receipt
  rw [←ht,←mean_left]
  refine mean_mono _ fun x => ?_
  unfold Tree.chance Tree.avg
  rw [←mean_left]
  refine mean_le _ fun y hy => ?_
  by_cases hh : P.close t (2*j) L x y
  · rw [bit_yes hh]
    have he : P.key (2*j) y.1 = P.key (2*j) x.1 := (P.tree ν hν).supp.mp hy
    rw [P.even] at he
    obtain ⟨hn,hD⟩ := hh
    rw [P.odd] at hn
    rw [show 2*j/2=j by omega] at hD
    obtain ⟨i,hd,hi⟩ := (P.step j).move.hit _ _ he.symm hn
    rw [mul_assoc 64]
    exact (incident (t:=t*L) hd (by rw [←mul_assoc]; exact hD i)).trans
      (mul_le_mul_of_nonneg_left hi (exp_pos _).le)
  rw [bit_no hh]
  exact mul_nonneg (exp_pos _).le ((P.step j).move.nn _ _)

end Route
end Atlas

end SimilarityDimension
