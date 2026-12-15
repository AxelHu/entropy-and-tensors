import SimilarityDimension.BitCost

/-! A finite Jensen–Shannon divergence: a lower bound by testing one bounded statistic. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ X Y : Type*} [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω) (f : Bool → Ω → X)

def readBit (w : Bool × Ω) := f w.1 w.2

def JS := mi (indep fair μ) Prod.fst (readBit f)

theorem js_signal (u : X → ℝ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    a * (mean μ (fun x => u (f true x)) - mean μ (fun x => u (f false x))) / 2 -
      2*a^2 ≤ JS μ f := by
  have he := bit_KL (indep fair μ) Prod.fst (readBit f) (fun x => a*u x) (fun x => by
    rw [abs_of_nonneg (mul_nonneg ha (hu x).1)]
    exact (mul_le_of_le_one_right ha (hu x).2).trans hb)
  let v (b : Bool) (x : Ω) := if b then a*u (f b x) else -(a*u (f b x))
  have hv (b : Bool) (x : Ω) : |v b x| ≤ a := by
    unfold v
    split <;> simp only [abs_neg,abs_of_nonneg (mul_nonneg ha (hu _).1)] <;>
      exact mul_le_of_le_one_right ha (hu _).2
  have hh : CE (indep fair μ) (readBit f) Prod.fst ≤
      mean (indep fair μ) (fun w => log 2+2*a^2 - v w.1 w.2) := by
    refine he.trans (mean_mono _ fun w => ?_)
    change -log ((1+v w.1 w.2)/2) ≤ _
    have hi := (hv w.1 w.2).trans hb
    rw [log_div (by linarith [(abs_le.mp hi).1]) (by norm_num)]
    linarith [log_linear hi,sq_le_sq.mpr ((hv w.1 w.2).trans (le_abs_self a))]
  rw [mean_sub,mean_const,mean_indep fair μ v,mean_fair] at hh
  simp only [v,Bool.false_eq_true,↓reduceIte,mean_neg,mean_left] at hh
  rw [JS,mi]
  have hh' := (maps_fst fair μ).entropy id
  change (indep fair μ).H Prod.fst = _ at hh'
  rw [hh',fair_H]
  linarith

lemma js_flat {P : Ω → Ω → Prop} {δ a : ℝ} (ha : 0 < a) (hb : a ≤ 1/2)
    (h : JS μ f ≤ a*δ/2-2*a^2) (he : ∀ x y, f false x = f true y → P x y) :
    Offer μ P δ := by
  intro u v hu hv hp
  let w (z : X) := if hz : ∃ y, f true y = z ∧ 0 < μ.p y then
    mean (post μ (f true) hz.choose) u else 0
  have hw (z : X) : 0 ≤ w z ∧ w z ≤ 1 := by
    dsimp [w]
    split
    · exact ⟨mean_nn _ (fun y => (hu y).1),
        (mean_mono _ (fun y => (hu y).2)).trans_eq (mean_const _ _)⟩
    exact ⟨le_rfl,zero_le_one⟩
  have h₁ : mean μ (fun y => w (f true y)) = mean μ u := by
    rw [← disintegrate μ (f true) u]
    refine mean_eq _ fun y hy => ?_
    dsimp [w]
    split
    next hh => rw [post_eq μ (f true) hh.choose_spec.1]
    next hh => exact (hh ⟨y,rfl,hy⟩).elim
  have h₂ : mean μ (fun x => w (f false x)) ≤ mean μ v := by
    refine mean_mono _ fun x => ?_
    dsimp [w]
    split
    next hh =>
      rw [←mean_const (post μ (f true) hh.choose) (v x)]
      exact mean_le _ fun z hz => hp x z (he _ _
        (((post_pos μ (f true) hh.choose_spec.2).mp hz).2.trans hh.choose_spec.1).symm)
    exact (hv x).1
  have hi := js_signal μ f w hw ha.le hb
  rw [h₁] at hi
  apply le_of_mul_le_mul_left _ ha
  nlinarith

end SimilarityDimension
