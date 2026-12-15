import DiagonalDimension.ExactMask
import DiagonalDimension.Exceptional

/-! Long independent superletters: all but O(1/n) of the words admit a short list of exact labels and a lower bound on contraction. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {Ω X : Type*} [Fintype Ω] [DecidableEq X] {n : ℕ}

def seriesKey (f : Ω → X) (w : W Ω n) := fun j => f (w j)

theorem word_list (μ : Law Ω) (h : ∀ x, 0 < μ.p x) (f : Ω → X) (l : Ω → ℝ) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ U : Finset (W Ω n),
      lost (words μ n) U ≤ C / n ∧
      (∀ w ∈ U, n*(mean μ l-1) ≤ ∑ j, l (w j)) ∧
      ((U.image (seriesKey f)).card:ℝ) ≤ Real.exp (n*(μ.H f+1)) := by
  let g : Bool → Ω → ℝ := fun i => if i then info μ f else l
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => power μ (g i))).bddAbove
  refine ⟨Fintype.card Bool * c, fun n hn => ?_⟩
  let r (i : Bool) (_ : Fin n) := g i
  let U : Finset (W Ω n) := univ.filter fun x => ∀ i, |dev μ (r i) x| ≤ n
  have H (i j) : power μ (r i j) ≤ c := hc (Set.mem_range_self _)
  refine ⟨U,?_,?_,?_⟩
  · have hd := fluctuations μ r H n (Nat.cast_nonneg _)
    have hu : Uᶜ = univ.filter (fun x => ∃ i, (n:ℝ) < |dev μ (r i) x|) := by
      ext x
      simp only [U,mem_compl,mem_filter,mem_univ,true_and,not_forall,not_le]
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    rw [lost_eq,hu,le_div_iff₀ hp,←mul_le_mul_iff_left₀ hp]
    rw [mul_assoc,←sq,show Fintype.card Bool * c * (n:ℝ) = (Fintype.card Bool:ℝ) * (n*c) by ring]
    convert hd using 5
  · intro x hx
    have he := (abs_le.mp ((mem_filter.mp hx).2 false)).1
    simp only [dev,r,g,Bool.false_eq_true,if_false,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at he
    linarith
  refine key_count (words μ n) _ _ _ fun x hx => ?_
  have he := (abs_le.mp ((mem_filter.mp hx).2 true)).2
  simp only [dev,r,g,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,info_mean] at he
  have hm : prob (words μ n) (seriesKey f) (seriesKey f x) =
      Real.exp (-(∑ j, info μ f (x j))) := by
    unfold info
    rw [←sum_neg_distrib,Real.exp_sum]
    simp only [neg_neg,Real.exp_log (prob_pos μ f (h _))]
    exact varying_prob μ (fun _ => f) x
  rw [hm,Real.exp_le_exp,neg_le_neg_iff]
  linarith

end SimilarityDimension
