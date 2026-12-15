import DiagonalDimension.LawMap

/-! Move finite laws into a common alphabet, keeping support information. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

lemma sum_push (μ : Law Ω) (g : Ω → Γ) (f : Γ → ℝ) :
    mean μ (fun x => f (g x)) = ∑ y, prob μ g y * f y := by
  rw [source_sum]
  refine sum_subset (subset_univ _) fun y _ hy => ?_
  have h : (univ.filter fun x => g x = y) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => hy (mem_image.mpr ⟨x,mem_univ _,(mem_filter.mp hx).2⟩)
  rw [prob,h,mass,sum_empty,zero_mul]

def push (μ : Law Ω) (g : Ω → Γ) : Law Γ where
  p := prob μ g
  nn := prob_ge μ g
  total := by simpa using (sum_push μ g fun _ => 1).symm

lemma maps_push (μ : Law Ω) (g : Ω → Γ) : maps μ (push μ g) g := sum_push μ g

lemma push_pos {μ : Law Ω} {g : Ω → Γ} {y : Γ}
    (hy : 0 < (push μ g).p y) : ∃ x, g x = y ∧ 0 < μ.p x := by
  by_contra! h
  exact hy.not_ge (sum_nonpos fun x hx => h x (mem_filter.mp hx).2)

end DiagonalDimension
