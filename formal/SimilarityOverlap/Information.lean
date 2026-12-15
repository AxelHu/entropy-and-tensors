import SimilarityOverlap.Branch

/-! A common finite observation pays for all successful tests through the relative entropy chain rule. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {Ω Z : Type*} [Fintype Ω]

def info (P Q : Law Ω) (O : Ω → Z) :=
  mean P fun y => Real.log (prob P O (O y)) - Real.log (prob Q O (O y))

lemma info_test (P Q : Law Ω) (O : Ω → Z)
    (h : ∀ x, 0 < P.p x → 0 < Q.p x) (f : Z → ℝ) :
    mean P (fun x => f (O x)) + 1 - mean Q (fun x => Real.exp (f (O x))) ≤ info P Q O := by
  have hb (z : Z) :
      prob P O z * (f z + 1 - (Real.log (prob P O z) - Real.log (prob Q O z))) ≤
        prob Q O z * Real.exp (f z) := by
    rcases (prob_ge P O z).eq_or_lt with he | hp
    · rw [←he,zero_mul]
      exact mul_nonneg (prob_ge _ _ _) (Real.exp_pos _).le
    obtain ⟨x,hx,hz⟩ := prob_of_pos P hp
    have hq : 0 < prob Q O z := hz ▸ prob_pos Q O (h x hx)
    have ha := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos hq (Real.exp_pos (f z))) hp)
    rw [Real.log_div (mul_pos hq (Real.exp_pos _)).ne' hp.ne',
      Real.log_mul hq.ne' (Real.exp_pos _).ne',Real.log_exp] at ha
    rw [mul_comm,←le_div_iff₀ hp]
    linarith
  have hh := sum_le_sum (s := univ.image O) fun z _ => hb z
  rw [←source_sum P O (fun z => f z + 1 - (Real.log (prob P O z) - Real.log (prob Q O z))),
      ←source_sum Q O (fun z => Real.exp (f z)), mean_sub, mean_add, mean_const] at hh
  unfold info
  linarith

namespace Tree
variable {K : Type*} (T : Tree Ω K) (O : Ω → Z)

def gain (i : ℕ) (x : Ω) := info (T.cond (i+1) x) (T.cond i x) O

lemma gain_test (i : ℕ) (x : Ω) (f : Z → ℝ) :
    T.avg (i+1) x (fun y => f (O y)) + 1 -
      T.avg i x (fun y => Real.exp (f (O y))) ≤ T.gain O i x :=
  info_test _ _ O (fun y hy => T.supp.mpr (T.refines i (i+1)
    (Nat.le_succ _) y x (T.supp.mp hy))) f

lemma gain_nn (i : ℕ) (x : Ω) : 0 ≤ T.gain O i x := by
  simpa only [avg,Real.exp_zero,mean_const,zero_add,sub_self] using
    T.gain_test O i x (fun _ => 0)

lemma gain_event (i : ℕ) (x : Ω) (E : Z → Prop) {a : ℝ} (ha : 32 ≤ a)
    (hp : 1/3 ≤ T.chance (i+1) x (fun y => E (O y)))
    (hq : T.chance i x (fun y => E (O y)) ≤ 4 * Real.exp (-a)) :
    a / 6 ≤ T.gain O i x := by
  have h := T.gain_test O i x (fun z => a * bit (E z))
  have he : T.avg i x (fun y => Real.exp (a * bit (E (O y)))) ≤ 5 := by
    have hs : T.avg i x (fun y => 1 + Real.exp a * bit (E (O y))) ≤ 5 := by
      unfold avg
      rw [mean_add,mean_const,mean_left]
      unfold chance avg at hq
      have hl := mul_le_mul_of_nonneg_left hq (Real.exp_pos a).le
      rw [mul_left_comm (Real.exp a) 4 _,←Real.exp_add,add_neg_cancel,Real.exp_zero] at hl
      linarith
    refine le_trans (T.avg_le _ _ fun y _ => ?_) hs
    by_cases hh : E (O y)
    · rw [bit_yes hh,mul_one,mul_one]; linarith
    simp [hh]
  have hv := mul_le_mul_of_nonneg_left hp (show 0 ≤ a by linarith)
  unfold chance avg at hv
  unfold avg at h he
  rw [mean_left] at h
  linarith

lemma mean_gain (i : ℕ) :
    mean T.μ (T.gain O i) = CE T.μ (T.key i) O - CE T.μ (T.key (i+1)) O := by
  let R (j : ℕ) (x y : Ω) := -Real.log (prob (T.cond j x) O (O y))
  have hr (j l : ℕ) (h : j ≤ l) :
      mean T.μ (fun x => T.avg l x (R j x)) = mean T.μ (fun y => R j y y) := by
    refine disintegrate_on T.μ (T.key l) (R j) fun x y e => ?_
    simp only [R,T.stable (T.refines j l h x y e)]
  have hh (j : ℕ) : CE T.μ (T.key j) O = mean T.μ (fun y => R j y y) := by
    refine Eq.trans ?_ (hr j j le_rfl)
    rw [CE_eq]
    exact mean_eq _ (fun x _ => H_mean _ _)
  have hg (x : Ω) : T.gain O i x =
      T.avg (i+1) x (R i x) - T.avg (i+1) x (R (i+1) x) := by
    unfold avg
    rw [←mean_sub]
    refine mean_eq _ fun y _ => ?_
    unfold R
    ring
  rw [hh, hh, ←hr i (i+1) (Nat.le_succ _), ←hr (i+1) (i+1) le_rfl, ←mean_sub]
  exact mean_eq _ fun x _ => hg x

theorem total_gain (N : ℕ) :
    (∑ i ∈ range N, mean T.μ (T.gain O i)) = CE T.μ (T.key 0) O - CE T.μ (T.key N) O := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,T.mean_gain];ring

end Tree

end SimilarityOverlap
