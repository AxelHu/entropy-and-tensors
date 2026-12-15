import SimilarityDimension.Information
import DiagonalDimension.Surprise

/-! A finite transfer principle for an approximately measure-preserving displacement. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω K F : Type*} [Fintype Ω] (μ : Law Ω) (k : Ω → K) (f : Ω → F)
  (R : ℕ → Ω → Ω → Prop)

def Offer (P : Ω → Ω → Prop) (δ : ℝ) :=
  ∀ u v : Ω → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ 1) → (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    (∀ x y, P x y → u y ≤ v x) → mean μ u ≤ mean μ v + δ

def charge (j : ℕ) (x : Ω) :=
  mean μ fun y => if R j x y then (prob μ k (k y))⁻¹ else 0

def clipped (j : ℕ) (x : Ω) := min (charge μ k R j x) 1

lemma clipped_range (j : ℕ) (x : Ω) : 0 ≤ clipped μ k R j x ∧ clipped μ k R j x ≤ 1 := by
  refine ⟨le_min (mean_nn _ fun y => ?_) zero_le_one,min_le_right _ _⟩
  split
  exact inv_nonneg.mpr (prob_ge _ _ _)
  exact le_rfl

lemma clipped_le {i j : ℕ} {x y : Ω} (h : ∀ z, R i x z → R j y z) :
    clipped μ k R i x ≤ clipped μ k R j y := by
  refine min_le_min (mean_mono _ fun z => ?_) le_rfl
  by_cases hz : R i x z
  · simp [hz,h z hz]
  rw [if_neg hz]
  split
  exact inv_nonneg.mpr (prob_ge _ _ _)
  exact le_rfl

lemma charge_equal {x : Ω} (hx : 0 < μ.p x)
    (hr : ∀ y, R 0 x y ↔ k y = k x ∧ f y = f x) :
    clipped μ k R 0 x = prob (post μ k x) f (f x) := by
  have he : charge μ k R 0 x =
      mean μ (fun y => (if finer k f y = finer k f x then 1 else 0) * (prob μ k (k x))⁻¹) := by
    refine mean_eq μ fun y _ => ?_
    by_cases e : k y = k x <;> by_cases h : f y = f x <;> simp [hr,e,h,finer]
  rw [clipped,he,mean_right]
  have hi : mean μ (fun y => if finer k f y = finer k f x then (1:ℝ) else 0) =
      prob μ (finer k f) (finer k f x) := by
    simp [mean,prob,mass,mul_ite,sum_filter]
    exact sum_congr rfl fun y _ => by split <;> simp_all only
  rw [hi,←div_eq_mul_inv,←post_prob μ k f hx]
  exact min_eq_left (mass_le_one _ _)

lemma charge_start (hr : ∀ x y, R 0 x y ↔ k y = k x ∧ f y = f x)
    (a : ℝ) : a + 1 - exp a * mean μ (clipped μ k R 0) ≤ CE μ k f := by
  rw [←surprise_mean,← mean_left,← mean_const μ (a+1),←mean_sub]
  refine mean_le _ fun x hx => ?_
  have hp := (post_pos μ k hx (y:=x)).mpr ⟨hx,rfl⟩
  rw [charge_equal μ k f R hx (hr x),surprise_post μ k f hx hp,info]
  have hq := prob_pos _ f hp
  have he := log_le_sub_one_of_pos (mul_pos (exp_pos a) hq)
  rw [log_mul (exp_pos _).ne' hq.ne', log_exp] at he
  linarith

lemma offer_chain {P : Ω → Ω → Prop} {δ : ℝ} (h : Offer μ P δ)
    (hb : ∀ j x y z, P x y → R j y z → R (j+1) x z) (n : ℕ) :
    mean μ (clipped μ k R 0) ≤ mean μ (clipped μ k R n) + n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := h _ _ (clipped_range μ k R n) (clipped_range μ k R (n+1))
      (fun x y he => clipped_le μ k R (fun z => hb n x y z he))
    rw [Nat.cast_succ]
    linarith

end SimilarityDimension
