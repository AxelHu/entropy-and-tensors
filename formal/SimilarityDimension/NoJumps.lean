import SimilarityDimension.MeterWindow
import SimilarityDimension.LiftPair

/-! An inexpensive test resolution for all scalar-preserving self-couplings of all words of any one length. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Real

variable {c C δ ε : ℝ}

theorem no_jumps (hs : D.Strict) (hc : 0 < c) (C : ℝ) (he : 0 < ε) :
    ∃ δ T₀ : ℝ, 0 < δ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ M : ℕ, ∃ t : ℝ, T ≤ t ∧ t ≤ 3*T ∧
      ∀ {Γ : Type*} [Fintype Γ] (σ : Law Γ) (r : Γ → Bool → W A M),
      (∀ b, maps σ (D.law M) (fun x => r x b)) →
      (∀ x, 0 < σ.p x → D.L (r x false) = D.L (r x true)) →
      D.jumpMass σ r t c C δ ≤ ε := by
  obtain ⟨I⟩ := D.instrument hs D.alpha_pos (half_pos hc) (exp D.high*(C+c/2))
  have hp := mul_pos I.amount_pos D.rebate_pos
  obtain ⟨r₀,hr₀⟩ := D.meter_window (mul_pos hp he) I.k
  let δ := min (c/2) (I.δ/2)
  refine ⟨δ,max r₀ I.T,lt_min (half_pos hc) (half_pos I.pos),fun T ht M => ?_⟩
  obtain ⟨N,n,K,t,h₁,h₂,ht₁,ht₂,hn,hv⟩ := hr₀ T ((max_le_iff.mp ht).1) M
  refine ⟨t,ht₁,ht₂,fun {Γ} _ σ r hr hh => ?_⟩
  have hi := I.invoice (D.stopping h₁ h₂).law D.stage K D.alpha_pos (D.stage_range h₁ h₂)
    (D.attached h₁ h₂ hr).law (attachPair r) (D.attached_law h₁ h₂ hr hh)
    ((max_le_iff.mp ht).2.trans ht₁) hn
  have hc' := D.attached_capture (t:=t) (c:=c) (C:=C) h₁ h₂ hr
    (min_le_left _ (I.δ/2)) (min_le_right _ _)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_assoc]
  exact ((mul_le_mul_of_nonneg_left hc' I.amount_pos.le).trans hi).trans hv

def SmallJumps (M : ℕ) (t c C δ ε : ℝ) :=
  ∀ τ : W A M → W A M, Function.Involutive τ →
    (∀ x, (D.law M).p x = (D.law M).p (τ x)) → (∀ x, D.L x = D.L (τ x)) →
    mean (D.law M) (fun x => mark ((D.pose x).Jump (D.pose (τ x)) D.radius t c C δ)) ≤ ε

theorem no_involution (hs : D.Strict) (hc : 0 < c) (C : ℝ) (he : 0 < ε) :
    ∃ δ T₀ : ℝ, 0 < δ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ M : ℕ, ∃ t : ℝ, T ≤ t ∧ t ≤ 3*T ∧
      D.SmallJumps M t c C δ ε := by
  obtain ⟨δ,T₀,hd,ht⟩ := D.no_jumps hs hc C he
  refine ⟨δ,T₀,hd,fun T hT M => ?_⟩
  obtain ⟨t,h₁,h₂,h⟩ := ht T hT M
  refine ⟨t,h₁,h₂,fun τ ht hp hl => ?_⟩
  let r (x : W A M) (b : Bool) := if b then τ x else x
  refine h (D.law M) r ?_ (fun x _ => hl x)
  intro b
  cases b
  · exact maps_id _
  exact maps_equiv _ _ ⟨τ,τ,ht,ht⟩ hp

end SIFS

end SimilarityDimension
