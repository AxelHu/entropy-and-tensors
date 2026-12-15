import SimilarityDimension.Rate
import SimilarityDimension.Speed

/-! A finite prefix information inequality and its one-step suffix budget. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {Ω K X : Type*} [Fintype Ω]

variable {Y Z T : Type*}

def mi (μ : Law Ω) (f : Ω → X) (g : Ω → Y) := μ.H f - CE μ g f

lemma mi_swap (μ : Law Ω) (f : Ω → X) (g : Ω → Y) :
    mi μ f g = mi μ g f := by
  rw [mi,mi,CE,CE,H_swap μ f g]
  ring

lemma mi_nn (μ : Law Ω) (f : Ω → X) (g : Ω → Y) :
    0 ≤ mi μ f g := sub_nonneg.mpr (CE_le _ _ _)

lemma mi_le (μ : Law Ω) (f : Ω → X) (g : Ω → Y) :
    mi μ f g ≤ μ.H g := by
  rw [mi_swap,mi]
  exact sub_le_self _ (CE_nn _ _ _)

lemma mi_mono (μ : Law Ω) (f : Ω → X) (g : Ω → Y) (r : Ω → Z) :
    mi μ f g ≤ mi μ f r + CE μ r g := by
  unfold mi
  linarith [CE_upper μ f r g le_rfl]

lemma prefix_step (μ : Law Ω) (x : Ω → X) (g : Ω → Y) (r : Ω → Z) (s : Ω → T)
    {a b : ℝ} (h : CE μ r g ≤ a) (e : CE μ (finer x r) s ≤ b) :
    mi μ x g + CE μ x s ≤ μ.H r + (a+b) := by
  have he := mi_mono μ x g r
  rw [mi_swap μ x r] at he
  unfold mi at he ⊢
  linarith [CE_upper' μ s x r e]

lemma mi_map {Γ : Type*} [Fintype Γ] {μ : Law Ω} {ν : Law Γ}
    {e : Ω → Γ} (h : maps μ ν e) (f : Γ → X) (g : Γ → Y) :
    mi μ (fun x => f (e x)) (fun x => g (e x)) = mi ν f g := by
  rw [mi,mi,h.ce,h.entropy]


variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

def report (w : W A n) := (D.L w, D.Q w)
def bill (n : ℕ) := (D.law n).H D.report

lemma bill_eq (n : ℕ) : D.bill n = (D.law n).H D.L + D.reading n :=
  H_couple _ _ _

theorem bill_cap (n : ℕ) :
    D.bill n ≤ (Fintype.card A:ℝ) * Real.log (n+1) + (n*D.s + D.toll) := by
  rw [bill_eq]
  exact add_le_add (D.type_cost n (D.law n)) (D.reading_upper _)

lemma second_fee (w : W A m) (n : ℕ) :
    CE (D.law n) (fun x => D.report (cat (w,x))) D.report ≤ cellFee E (finrank ℝ E) := by
  let f (x : W A n) := D.report (cat (w,x))
  have hh {x y : W A n} (e : f x = f y) : D.L x = D.L y := by
    have he : D.L (cat (w,x)) = D.L (cat (w,y)) := (Prod.mk.inj e).1
    simp only [L_cat,mul_right_inj' (D.Lne w)] at he
    exact he
  refine le_trans (CE_mono _ _ D.report D.Q (fun _ _ e h => Prod.ext (hh e) h)) ?_
  refine reading_fee _ _ D.P fun x y e => ?_
  rw [←D.back w y x (hh e)]
  exact bucket_bound (Prod.mk.inj e).2

end SIFS

end SimilarityDimension
