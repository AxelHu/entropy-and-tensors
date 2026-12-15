import SimilarityDimension.Events
import DiagonalOverlap.Uniform

/-! Pushing a good set through a law-preserving map and bounds for a separated finite sample. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ K I J : Type*} [Fintype Ω] [Fintype Γ]
    {P Q : Ω → Prop} {μ : Law Ω} {ν : Law Γ} {B R s : ℝ}

lemma pct_gate {k : Ω → Γ} (h : maps μ ν k) (P : Ω → Prop) :
    ∃ Q : Γ → Prop, pct ν (fun x => ¬Q x) ≤ 2*pct μ (fun x => ¬P x) ∧
    ∀ f : Γ → ℝ, (∀ x, 0 ≤ f x) →
      mean ν (fun x => mark (Q x)*f x) ≤ 2*mean μ (fun w => mark (P w)*f (k w)) := by
  let Q (x : Γ) := ∃ w, k w=x ∧ 1/2 ≤ pct (post μ k w) P
  refine ⟨Q,?_,fun f hf => ?_⟩
  · rw [←maps_pct h,pct_disintegrate μ k (fun x => ¬P x),←mean_left]
    refine mean_mono μ fun w => ?_
    by_cases hh : Q (k w)
    · rw [mark_false (not_not.mpr hh)]
      exact mul_nonneg (by norm_num) (pct_nn _ _)
    have hn : ¬1/2 ≤ pct (post μ k w) P := fun h' => hh ⟨w,rfl,h'⟩
    rw [pct_sub,mark_true hh]
    linarith
  rw [←h,←disintegrate μ k (fun w => mark (P w)*f (k w)),←mean_left]
  refine mean_le μ fun w hw => ?_
  have he : mean (post μ k w) (fun y => mark (P y)*f (k y)) = pct (post μ k w) P * f (k w) := by
    rw [pct,←mean_right]
    exact mean_eq _ fun y hy => by rw [((post_pos μ k hw).mp hy).2]
  rw [he,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf _)
  by_cases hh : Q (k w)
  · rw [mark_true hh]
    obtain ⟨y,hy,hp⟩ := hh
    rw [post_eq _ _ hy] at hp
    linarith
  rw [mark_false hh]
  exact mul_nonneg (by norm_num) (pct_nn _ _)

lemma uniform_sole {n : ℕ} [Nonempty (Fin n)] {P : Fin n → Prop}
    (hs : ∀ i j, P i → P j → i=j) : pct (uniform (Fin n)) P ≤ (n:ℝ)⁻¹ := by
  by_cases h : ∃ i, P i
  · obtain ⟨i,hi⟩ := h
    have hn := pct_mono (uniform (Fin n)) (P:=P) (Q:=fun j => i=j) (fun j => hs i j hi)
    simpa [pct,mark,hit] using hn.trans_eq (uni_hit i)
  rw [pct_none _ (not_exists.mp h)]
  positivity

end SimilarityDimension
