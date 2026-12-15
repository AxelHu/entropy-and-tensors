import SimilarityDimension.ScanRange

/-! An exponentially accurate comparison in the logarithmic parameter uses only sublinear overhead. -/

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
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {k : ℕ}

variable {D} {z : E} {η M : ℝ}

variable {g j l f : ℕ} {τ : ℝ} {x y u v : W A n} {V : Submodule ℝ E}

variable {d K : ℝ}

def horizon (n : ℕ) := 1+log ((n:ℝ)+3)

lemma horizon_limit : Tendsto horizon atTop atTop := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp only [Function.comp,horizon]
  exact le_trans (log_le_log (by positivity) (by linarith : (n:ℝ) ≤ n+3)) (by linarith)

lemma time_fits {ε : ℝ} (he : 0 < ε) (B : ℝ) (hb : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, (mixTime (horizon n):ℝ)*B ≤ n*ε := by
  have he' : 0 < 4*exp 1 := by positivity
  filter_upwards [horizon_limit.eventually (small_mixTime (B*(4*exp 1)/ε) (by positivity)),
    eventually_ge_atTop (1:ℕ)] with n ht hn
  have h₁ : exp (horizon n) ≤ n*(4*exp 1) := by
    rw [horizon,exp_add,exp_log (by positivity)]
    rw [←mul_assoc,mul_comm _ (exp 1)]
    exact mul_le_mul_of_nonneg_left (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn] :
      (n:ℝ)+3 ≤ n*4) (exp_pos 1).le
  rw [←mul_div_assoc,←mul_assoc] at ht
  have h₂ := (div_le_iff₀ he).mp (le_trans (le_add_of_nonneg_right (by norm_num)) (ht.trans h₁))
  exact (mul_le_mul_iff_left₀ he').mp (by linarith only [h₂])

omit [FiniteDimensional ℝ E] in
lemma time_budget (D : SIFS A E) {ε : ℝ} (he : 0 < ε) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ i : ℕ, (i:ℝ) ≤ n*ε ∧
      (((mixTime (horizon n)+mixTime (horizon n)*b):ℕ):ℝ) ≤ n*ε ∧
      (((mixTime (horizon n)+mixTime (horizon n)*b):ℕ):ℝ)*D.high ≤ octave i := by
  let a := D.high/log 4
  have ha : 0 ≤ a := div_nonneg D.high_pos.le octave_pos.le
  let B := ((b:ℝ)+1)*(1+a)+1
  filter_upwards [time_fits he B (by unfold B; positivity),
    horizon_limit.eventually (eventually_ge_atTop 0)] with n ht hn
  let F := mixTime (horizon n)
  have hF : (1:ℝ) ≤ F := (one_le_exp (by linarith : 0 ≤ horizon n / 2)).trans (Nat.le_ceil _)
  let g := ((F+F*b:ℕ):ℝ)
  have hg : g = (F:ℝ)*((b:ℝ)+1) := by unfold g;push_cast;ring
  have hb : g*(1+a)+F ≤ n*ε := by rw [hg];unfold B at ht;change (F:ℝ)*_ ≤ _ at ht;linarith only [ht]
  have h₀ : 0 ≤ g := Nat.cast_nonneg _
  refine ⟨⌈g*a⌉₊,?_,by change g ≤ _;linarith [mul_nonneg h₀ ha],?_⟩
  · linarith only [Nat.ceil_lt_add_one (mul_nonneg h₀ ha),hF,hb,h₀]
  apply (div_le_iff₀ octave_pos).mp
  rw [mul_div_assoc]
  exact Nat.le_ceil _

end SIFS

end SimilarityDimension
