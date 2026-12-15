import SimilarityDimension.BitPrice

/-! Finite event estimates and disintegration bookkeeping for scale-dependent tests. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ K I J : Type*} [Fintype Ω] [Fintype Γ]
    {P Q : Ω → Prop} {μ : Law Ω} {ν : Law Γ} {B R s : ℝ}


def pct (μ : Law Ω) (P : Ω → Prop) := mean μ fun x => mark (P x)

lemma pct_nn (μ : Law Ω) (P : Ω → Prop) : 0 ≤ pct μ P :=
  mean_nn _ fun _ => mark_nn _

lemma pct_le (μ : Law Ω) (P : Ω → Prop) : pct μ P ≤ 1 :=
  (mean_mono _ fun x => mark_le (P x)).trans_eq (mean_const μ _)

lemma pct_mono (μ : Law Ω) (h : ∀ x, P x → Q x) : pct μ P ≤ pct μ Q :=
  mean_mono μ fun x => mark_mono (h x)

lemma pct_le_of (μ : Law Ω) (h : ∀ x, 0 < μ.p x → P x → Q x) : pct μ P ≤ pct μ Q :=
  mean_le μ fun x hx => mark_mono (h x hx)

lemma pct_sub (μ : Law Ω) (P : Ω → Prop) :
    pct μ (fun x => ¬ P x) = 1-pct μ P := by
  have h (x : Ω) : mark (¬P x) = 1-mark (P x) := by by_cases hp : P x <;> simp [hp,mark]
  simp only [pct,h,mean_sub,mean_const]

lemma pct_all (μ : Law Ω) (h : ∀ x, P x) : pct μ P = 1 := by simp [pct,mark,h]
lemma pct_none (μ : Law Ω) (h : ∀ x, ¬P x) : pct μ P = 0 := by simp [pct,mark,h]

lemma pct_two (μ : Law Ω) (P Q A : Ω → Prop)
    (h : ∀ x, P x → Q x ∨ A x) :
    pct μ P ≤ pct μ Q + pct μ A := by
  unfold pct
  rw [←mean_add]
  refine mean_mono _ fun x => ?_
  by_cases hp : P x
  · rcases h x hp with hh|hh
    · rw [mark_true hh]
      exact (mark_le _).trans (le_add_of_nonneg_right (mark_nn _))
    rw [mark_true hh]
    exact (mark_le _).trans (le_add_of_nonneg_left (mark_nn _))
  rw [mark_false hp]
  exact add_nonneg (mark_nn _) (mark_nn _)

lemma pct_split (μ : Law Ω) (P Q : Ω → Prop) :
    pct μ P ≤ pct μ (fun x => ¬ Q x) + pct μ (fun x => Q x ∧ P x) := by
  exact pct_two _ _ _ _ (fun x hx => by by_cases h : Q x <;> simp [h,hx])

lemma pct_prob (μ : Law Ω) (k : Ω → K) (a : K) :
    pct μ (fun x => k x = a) = prob μ k a := by
  simp only [pct,mean,mark,mul_ite,mul_one,mul_zero,←sum_filter,prob,mass]

lemma pct_union (S : Finset I) (A : I → Ω → Prop)
    (h : ∀ x, P x → ∃ i ∈ S, A i x) (hc : ∀ i ∈ S, pct μ (A i) ≤ B) :
    pct μ P ≤ S.card*B := by
  have hi (x : Ω) : mark (P x) ≤ ∑ i ∈ S, mark (A i x) := by
    by_cases hp : P x
    · obtain ⟨i,hj,hh⟩ := h _ hp
      exact le_trans ((mark_le _).trans_eq (mark_true hh).symm)
        (single_le_sum (f:=fun i => mark (A i x)) (fun _ _ => mark_nn _) hj)
    rw [mark_false hp]
    exact sum_nonneg fun _ _ => mark_nn _
  refine (mean_mono μ hi).trans ?_
  rw [mean_sum,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum hc

lemma pct_prod (μ : Law Ω) (ν : Law Γ) (P : Ω × Γ → Prop) :
    pct (indep μ ν) P = mean μ (fun x => pct ν (fun y => P (x,y))) :=
  mean_indep _ _ (fun x y => mark (P (x,y)))

lemma pct_Fubini (μ : Law Ω) (ν : Law Γ) (P : Ω → Γ → Prop) :
    mean μ (fun x => pct ν (P x)) = mean ν (fun y => pct μ (fun x => P x y)) :=
  mean_mul _ _ (fun x y => mark (P x y))

lemma pct_disintegrate (μ : Law Ω) (k : Ω → K) (P : Ω → Prop) :
    pct μ P = mean μ (fun x => pct (post μ k x) P) := (disintegrate _ _ _).symm

lemma maps_pct {g : Ω → Γ} (h : maps μ ν g) (P : Γ → Prop) :
    pct μ (fun x => P (g x)) = pct ν P := h (fun x => mark (P x))

end SimilarityDimension
