import SimilarityDimension.Gate
import SimilarityDimension.HeavyCells

/-! A common gate on intermediate prefixes and a bound for the mass of contributing sections. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ K I J : Type*} [Fintype Ω] [Fintype Γ]
    {P Q : Ω → Prop} {μ : Law Ω} {ν : Law Γ} {B R s : ℝ}

def DensePart (ν : Law Γ) (A : Ω → Γ → Prop) (x : Ω) : Prop := 1/2 ≤ pct ν (A x)

lemma sparse_weight (μ : Law Ω) (ν : Law Γ) (A : Ω → Γ → Prop) :
    pct μ (fun w => ¬DensePart ν A w) ≤ 2*pct (indep μ ν) (fun w => ¬ A w.1 w.2) := by
  rw [pct_prod,←mean_left]
  refine mean_mono μ fun x => ?_
  by_cases hx : DensePart ν A x
  · rw [mark_false (not_not.mpr hx)]
    exact mul_nonneg (by norm_num) (pct_nn _ _)
  rw [mark_true hx,pct_sub]
  unfold DensePart at hx
  linarith

lemma dense_estimate (μ : Law Ω) (ν : Law Γ) (A : Ω → Γ → Prop)
    (T : Ω → Γ → Prop) {f : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ i, 0 < μ.p i → f i ≤ C)
    (hy : ∀ i, 0 < μ.p i → 0 < f i → DensePart ν A i ∧ ∀ w, T i w) :
    mean μ f ≤ C*(2*pct (indep μ ν) (fun w => A w.1 w.2 ∧ T w.1 w.2)) := by
  rw [pct_prod,←mean_left,←mean_left]
  refine mean_le μ fun i hi => ?_
  by_cases hf : 0 < f i
  · obtain ⟨hd,he⟩ := hy i hi hf
    simp only [he,and_true]
    exact (hb i hi).trans (le_mul_of_one_le_right hc (by unfold DensePart at hd;linarith))
  exact (le_of_not_gt hf).trans (mul_nonneg hc (mul_nonneg (by norm_num) (pct_nn _ _)))

lemma pct_witness (h : 0 < pct μ P) : ∃ w, P w := by
  by_contra! he
  exact (ne_of_gt h) (pct_none _ he)

lemma pct_prop (μ : Law Ω) (p : Prop) (P : Ω → Prop) :
    pct μ (fun w => p ∧ P w) = mark p * pct μ P := by
  by_cases h : p
  · simp [h,mark]
  simp [pct,h,mark]

lemma pct_prod_avg (μ : Law Ω) (ν : Law Γ) (P : Ω × Γ → Prop) :
    pct (indep μ ν) P = mean ν (fun y => pct μ (fun x => P (x,y))) :=
  (pct_prod μ ν P).trans (pct_Fubini μ ν fun x y => P (x,y))

lemma pct_gate_event {k : Ω → Γ} (h : maps μ ν k) (P : Ω → Prop) :
    ∃ Q : Γ → Prop, pct ν (fun x => ¬Q x) ≤ 2*pct μ (fun x => ¬P x) ∧
    ∀ T : Γ → Prop, pct ν (fun x => Q x ∧ T x) ≤ 2*pct μ (fun w => P w ∧ T (k w)) := by
  obtain ⟨Q,hq,he⟩ := pct_gate h P
  have h₀ (p q : Prop) : mark (p ∧ q) = mark p*mark q := by by_cases hp : p <;> simp [hp,mark]
  refine ⟨Q,hq,fun T => ?_⟩
  simp only [pct,h₀]
  exact he _ fun _ => mark_nn _

lemma maps_relay {Δ : Type*} [Fintype Δ] {κ : Law Δ}
    {g : Ω → Γ → Γ} {f : Δ → Γ → Γ}
    (hg : maps (indep μ ν) ν (fun w => g w.1 w.2))
    (hf : maps (indep κ ν) ν (fun w => f w.1 w.2)) :
    maps (indep μ (indep κ ν)) ν (fun w => g w.1 (f w.2.1 w.2.2)) := by
  intro F
  rw [←hg F]
  refine (mean_indep μ (indep κ ν) (fun x y => F (g x (f y.1 y.2)))).trans ?_
  rw [mean_indep μ ν (fun x y => F (g x y))]
  exact mean_eq μ fun x _ => hf (fun y => F (g x y))

end SimilarityDimension
