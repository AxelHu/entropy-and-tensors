import SimilarityDimension.Events

/-! Short lists and rare cells by posterior testing, without selecting a representative in each cell. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ K I J : Type*} [Fintype Ω] [Fintype Γ]
    {P Q : Ω → Prop} {μ : Law Ω} {ν : Law Γ} {B R s : ℝ}


def cellCredit (μ : Law Ω) (k : Ω → K) (f : Ω → I) (x : Ω) :=
  prob (post μ k x) f (f x)

def Popular (μ : Law Ω) (k : Ω → K) (f : Ω → I) (s : ℝ) (x : Ω) :=
  exp (-s) ≤ cellCredit μ k f x

lemma credit_mono {k : Ω → K} {f : Ω → I} {x y : Ω} (he : k y=k x) :
    cellCredit μ k f y = prob (post μ k x) f (f y) := by rw [cellCredit,post_eq _ _ he]

lemma rare_one {k : Ω → K} {f : Ω → I} {x : Ω} (c : I) :
    pct (post μ k x) (fun y => k y=k x ∧ ¬Popular μ k f s y ∧ f y=c) ≤ exp (-s) := by
  by_cases h : ∃ y, k y=k x ∧ ¬Popular μ k f s y ∧ f y=c
  · obtain ⟨y,he,hp,rfl⟩ := h
    refine le_trans (pct_mono _ (Q:=fun z => f z=f y) (fun z hz => hz.2.2)) ?_
    rw [pct_prob,←credit_mono he]
    exact (lt_of_not_ge hp).le
  rw [pct_none _ (not_exists.mp h)]
  exact (exp_pos _).le

lemma popular_slice {k : Ω → K} {f : Ω → I} (a : K) (A : Ω → Γ → Prop)
    (hB : 0 ≤ B) (hc : ∀ y, pct ν (A y) ≤ B) :
    pct ν (fun w => ∃ y, k y=a ∧ Popular μ k f s y ∧ ∀ z, f z=f y → A z w) ≤ exp s*B := by
  by_cases h : ∃ x, k x=a
  · obtain ⟨x,rfl⟩ := h
    let q := post μ k x
    let U (w : Γ) := ∃ y, k y=k x ∧ Popular μ k f s y ∧ ∀ z, f z=f y → A z w
    have hb (w : Γ) : exp (-s) * mark (U w) ≤ pct q (fun y => A y w) := by
      by_cases h : U w
      · rw [mark_true h,mul_one]
        obtain ⟨y,he,hp,hy⟩ := h
        refine le_trans hp ?_
        rw [credit_mono he,←pct_prob]
        exact pct_mono q hy
      rw [mark_false h,mul_zero]
      exact pct_nn _ _
    have ht := mean_mono ν hb
    rw [mean_left,←pct_Fubini q ν A,exp_neg] at ht
    exact (inv_mul_le_iff₀ (exp_pos _)).mp
      (ht.trans ((mean_mono q hc).trans_eq (mean_const _ _)))
  rw [pct_none _ (fun w hw => h (by obtain ⟨y,hy,_⟩ := hw;exact ⟨y,hy⟩))]
  positivity

theorem popular_list (μ : Law Ω) (k : Ω → K) (f : Ω → I) (s : ℝ) (S : Finset K)
    (A : Ω → Γ → Prop) {T : Γ → Prop}
    (hB : 0 ≤ B) (hc : ∀ y, pct ν (A y) ≤ B)
    (ht : ∀ w, T w → ∃ y, k y ∈ S ∧ Popular μ k f s y ∧ ∀ z, f z=f y → A z w) :
    pct ν T ≤ S.card*(exp s*B) := by
  refine pct_union S (fun a w => ∃ y, k y=a ∧ Popular μ k f s y ∧ ∀ z, f z=f y → A z w)
    ?_ (fun i _ => popular_slice i A hB hc)
  intro w hw
  obtain ⟨y,hy,he⟩ := ht w hw
  exact ⟨k y,hy,y,rfl,he⟩

end SimilarityDimension
