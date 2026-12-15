import SimilarityDimension.Rebase
import SimilarityDimension.EnergyMean

/-! At every fixed-length probe, at least one whole cylinder escapes the small affine target. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {b k : ℕ} {δ B τ : ℝ}


lemma miss_one {Ω : Type*} [Fintype Ω] (μ : Law Ω) {f : Ω → ℝ}
    (h : ∀ x, f x ≤ B) {w : Ω} (hw : f w = 0) :
    mean μ f ≤ (1-μ.p w)*B := by
  have hi := mean_at μ (fun x => B-f x) (fun x => sub_nonneg.mpr (h x)) w
  rw [hw,sub_zero,mean_sub,mean_const] at hi
  linarith

def misses (p : Param E) (s : ℝ) (x : W A n) :=
  mark (‖evalAt (D.B x) p‖ < s*‖p‖)

theorem dodge (hd : 0 < δ) (hf : D.Frame b δ) (k : ℕ)
    (hk : k*b ≤ n) (p : Param E) :
    mean (D.law n) (D.misses p (δ*exp (-(D.strain b*k)))) ≤
      exp (-(D.floorMass b*k)) := by
  induction k generalizing n p with
  | zero =>
    refine (mean_mono _ (g:=fun _ => (1:ℝ)) (fun _ => mark_le _)).trans ?_
    simp
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ n by omega)
    let s := δ*exp (-(D.strain b*(k+1)))
    have he : s ≤ δ := mul_le_of_le_one_right hd.le (exp_le_one_iff.mpr
      (by have := D.strain_pos b; exact neg_nonpos.mpr (by positivity)))
    let f (x : W A b) := mean (D.law m) fun y => D.misses p s (cat (x,y))
    have h1 (x : W A b) : f x ≤ exp (-(D.floorMass b*k)) := by
      refine le_trans (mean_mono _ fun y => ?_) (ih (by omega : k*b ≤ m) (D.rebase p x))
      refine mark_mono fun hh => ?_
      rw [rebase_test]
      have hx : D.B (cat (x,y)) = D.F x (D.B y) := D.B_cat _
      rw [hx] at hh
      refine lt_of_lt_of_le hh ?_
      have h2 := mul_le_mul_of_nonneg_left (D.rebase_scale p x)
        (by positivity : 0 ≤ δ*exp (-(D.strain b*k)))
      refine le_trans (le_of_eq ?_) h2
      unfold s
      rw [mul_add,mul_one,neg_add,exp_add];ring
    obtain ⟨x,hx⟩ := hf p
    have h2 : f x = 0 := by
      refine Eq.trans ?_ (mean_const (D.law m) 0)
      refine mean_eq _ fun y _ => mark_false (not_lt.mpr ?_)
      rw [D.B_cat]
      exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (hx _ (D.Bcap y))
    rw [D.mean_cat,Nat.cast_succ]
    refine (miss_one (D.law b) h1 h2).trans ?_
    rw [mul_add (D.floorMass b),mul_one,neg_add,exp_add,mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right
      (by linarith [D.floor_le x,add_one_le_exp (-D.floorMass b)]) (exp_pos _).le

end SIFS

end SimilarityDimension
