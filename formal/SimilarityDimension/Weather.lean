import SimilarityDimension.CloseCharge

/-! A deterministic entropy budget. Neither the number of scales nor the final word length enters the constants. -/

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

variable {Z : Type*} (O : Ω × Γ → Z)

def gainAtStart (D : Atlas Ω R I J) (s : ℕ) (ν : Law Γ) (O : Ω × Γ → Z) :=
  CE (indep D.μ ν) (fun x => D.start s x.1) O - CE (indep D.μ ν) Prod.fst O

lemma gain_control (N : ℕ) :
    CE (P.tree ν hν).μ ((P.tree ν hν).key 0) O -
    CE (P.tree ν hν).μ ((P.tree ν hν).key N) O ≤ gainAtStart D s ν O := by
  refine sub_le_sub ?_ (CE_coarse _ Prod.fst (fun p : Ω × Γ => P.key N p.1) _
    (fun x y e => congrArg _ e))
  show CE _ (fun p : Ω × Γ => P.key 0 p.1) _ ≤ _
  have hh : P.key 0 = D.start s := (P.even 0).trans P.root
  rw [hh]
  exact le_rfl

lemma factors (B : Band) {a : ℝ} (ha : 1 ≤ a) (d : ℕ) :
    0 ≤ B.priceFactor ∧ 0 ≤ B.runningFactor a d := by
  have hp := B.t_pos
  have hu := B.price
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  have ha' := zero_lt_one.trans_le ha
  unfold Band.priceFactor Band.runningFactor
  constructor <;> positivity

lemma moving_total (B : Band) (h : B.δ = 1) (T : ℕ)
    (hp : B.Provides (P.tree ν hν) (P.stages T) (P.close B.t) O)
    {a c f : ℝ} (ha : 1 ≤ a) (hb : width I J * exp (-a/2) ≤ B.t)
    (hc : ∀ M : ℕ, (∑ j ∈ range M, P.receipt j) ≤ c)
    (hf : ∀ M : ℕ, (∑ j ∈ range M, P.fixedCost j) ≤ f) :
    (∑ j ∈ range T, P.movingCost j) ≤
      B.priceFactor * gainAtStart D s ν O +
      B.runningFactor a (width I J) * (c+f) +
      (P.stages T).card * B.tiny (width I J) + 2*c := by
  let N := T+B.a*B.hi
  have hn (i : ℕ) (hi : i ∈ P.stages T) : i+B.a*B.hi ≤ 2*N := by
    obtain ⟨j,hj,_,rfl⟩ := P.positions hi
    unfold N
    omega
  rw [←P.totals ν hν]
  have he := B.finiteCharge (P.tree ν hν) (P.stages T) (P.close B.t) hp hn ha hb
  obtain ⟨hu,hv⟩ := factors B ha (width I J)
  refine he.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (P.gain_control ν hν O (2*N)) hu)
    (mul_le_mul_of_nonneg_left ((P.both_costs ν hν N).trans
      (add_le_add (hc N) (hf N))) hv)) le_rfl) ?_)
  exact (P.total_close ν hν B h T).trans (mul_le_mul_of_nonneg_left (hc T) zero_le_two)

end Route
end Atlas

end SimilarityDimension
