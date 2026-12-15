import SimilarityDimension.QuotientEntropy

/-! Under the similarity weights the unquotiented entropy per unit time is the similarity exponent unless an exact collision occurs. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Filter Topology
variable {s : ℝ}

omit [FiniteDimensional ℝ E] in
lemma natural_entropy (hp : ∀ a, D.μ.p a = D.r a ^ s) :
    D.μ.H id = s * D.chi := by
  rw [DiagonalDimension.H_id, chi, ← mean_left]
  refine mean_eq _ fun a _ => ?_
  rw [hp, Real.log_rpow (D.rpos _), step, mul_neg]

omit [FiniteDimensional ℝ E] in
lemma natural_word (hp : ∀ a, D.μ.p a = D.r a ^ s) (w : W A n) :
    D.L w ^ s = (D.law n).p w := by
  change _ = ∏ j, D.μ.p (w j)
  rw [D.L_prod]
  generalize (univ : Finset (Fin n)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi,Real.mul_rpow (D.rpos _).le
      (prod_nonneg fun j _ => (D.rpos _).le),ih,hp]

lemma natural_free (hp : ∀ a, D.μ.p a = D.r a ^ s)
    (ho : ∀ n, Function.Injective (D.F (n:=n)))
    (V : Submodule ℝ E) (hv : D.Stable V) (h0 : V = ⊥) :
    (D.down V hv).rate / D.chi = s := by
  have hf (n : ℕ) : Function.Injective ((D.down V hv).F (n:=n)) := by
    intro v w he
    apply ho n
    funext x
    have hx := (D.same_coset V hv w v).mp he x
    rwa [D.eval_word,D.eval_word,h0,Submodule.mem_bot,sub_eq_zero] at hx
  let Q := D.down V hv
  have hh (n : ℕ) : Q.exactH n = n * (s * D.chi) := by
    rw [exactH, H_inj _ (hf n),words_H _ Q.pos]
    exact congrArg (fun a : ℝ => (n:ℝ)*a) (D.natural_entropy hp)
  refine (div_eq_iff D.chi_pos.ne').mpr (tendsto_nhds_unique Q.exact_limit ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [hh, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn : (0:ℝ)<n).ne']


end SIFS

end SimilarityDimension
