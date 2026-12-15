import DiagonalDimension.DecayRate
import DiagonalDimension.Concave

/-! Regrouping into superletters preserves the complete finite affine law. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

def group (hm : 0 < m) : DIFS (W A m) I where
  μ := D.law m
  pos := D.law_pos
  r := D.L
  b := D.B
  rpos := D.Lpos
  rlt := D.L_lt hm

lemma group_chi (hm : 0 < m) (i : I) : (D.group hm).chi i = m * D.chi i := D.L_mean _ i

lemma group_separate (h : D.Separate) (hm : Odd m) : (D.group hm.pos).Separate := by
  intro i j he
  obtain ⟨a,ha⟩ := h i j he
  refine ⟨fun _ => a,?_⟩
  change D.L (fun _ : Fin m => a) i ≠ D.L (fun _ : Fin m => a) j
  simp only [L_prod,prod_const,card_univ,Fintype.card_fin]
  exact fun he => ha (hm.pow_inj.mp he)

def pairEval (f : (I → ℝ) → (I → ℝ) → ℝ) (x : W A n) := f (D.L x) (D.B x)

omit [Fintype I] in
lemma pair_eval (m n : ℕ) (f : (I → ℝ) → (I → ℝ) → ℝ) :
    mean (D.law (m+n)) (D.pairEval f) = mean (D.law m) (fun x =>
      mean (D.law n) (fun y => f (D.L x * D.L y) (D.B x + D.L x * D.B y))) := by
  rw [←maps_cat D.μ m n (D.pairEval f)]
  simp only [pairEval,L_cat,B_cat]
  exact mean_indep (D.law m) (D.law n) (fun x y => f (D.L x * D.L y) (D.B x + D.L x * D.B y))

omit [Fintype I] in
lemma pair_one (f : (I → ℝ) → (I → ℝ) → ℝ) :
    mean (D.law 1) (D.pairEval f) = mean D.μ (fun x => f (D.r x) (D.b x)) := by
  refine Eq.trans ?_ (maps_entry D.μ (0 : Fin 1) (fun x => f (D.r x) (D.b x)))
  exact mean_eq _ fun x _ => by simp [pairEval,L,B,rat,trn,List.ofFn_succ]

lemma group_law (hm : 0 < m) (n : ℕ) (f : (I → ℝ) → (I → ℝ) → ℝ) :
    mean ((D.group hm).law n) ((D.group hm).pairEval f) =
    mean (D.law (n*m)) (D.pairEval f) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.zero_mul]
    unfold pairEval
    simp [L,B,rat,trn]
  | succ n ih =>
    rw [Nat.succ_mul,pair_eval,pair_eval]
    let G := D.group hm
    let g (l b : I → ℝ) := mean (D.law m) (fun y => f (l * D.L y) (b + l * D.B y))
    refine Eq.trans ?_ (ih g)
    refine mean_eq _ fun x _ => ?_
    exact G.pair_one (fun l b => f (G.L x * l) (G.B x + G.L x * b))

end DIFS

end DiagonalDimension
