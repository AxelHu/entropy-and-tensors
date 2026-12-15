import SimilarityDimension.JumpFine

/-! A fixed instrument charging every macroscopic exchangeable displacement one positive price. -/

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

structure Instrument (a c C : ℝ) where
  k : ℕ
  nz : NeZero k
  δ : ℝ
  pos : 0 < δ
  T : ℝ
  large : (finrank ℝ E:ℝ) ≤ exp (width k) * (a*(δ/2))
  wide : (C+δ/2)*k < exp (width k)
  cheap : (finrank ℝ E:ℝ)/k ≤ testFee δ / 2
  shift : ∀ n : ℕ, ∀ t : ℝ, T ≤ t → t ≤ n * D.low →
    ∀ z : E, c ≤ ‖z‖ → ‖z‖ ≤ C →
    ¬ Offer (D.law n) (fun x y => ‖D.zoom t y - D.zoom t x - z‖ ≤ δ) δ

variable {a c C : ℝ}

theorem instrument (h : D.Strict) (ha : 0 < a) (hc : 0 < c) (C : ℝ) :
    Nonempty (D.Instrument a c C) := by
  obtain ⟨δ,T,hd,hh⟩ := D.no_shift h c C hc
  let d : ℝ := finrank ℝ E
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (max (C+δ/2)
    (max (d/(a*(δ/2))) (d/(testFee δ/2)))))
  simp only [max_lt_iff] at hk
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hk
  have h₅ : 0 < (k:ℝ) := by linarith
  have h₆ : 0 < testFee δ/2 := by have := testFee_pos hd; positivity
  refine ⟨⟨k,⟨by exact_mod_cast h₅.ne'⟩,δ,hd,T,?_,?_,?_,hh⟩⟩
  · rw [width_exp]
    exact (div_lt_iff₀ (by positivity)).mp h₃ |>.le.trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  · rw [width_exp]
    nlinarith
  · rw [div_le_iff₀ h₅,mul_comm]
    exact ((div_lt_iff₀ h₆).mp h₄).le

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {D}
namespace Instrument
variable (I : D.Instrument a c C)

instance : NeZero I.k := I.nz

def amount := testFee I.δ / 2
omit [FiniteDimensional ℝ E] in
lemma amount_pos : 0 < I.amount := half_pos (testFee_pos I.pos)

def value (μ : Law Ω) (f : Ω → Pose E) (K : ℝ) (n : ℕ) :=
  meter μ (D.law n) I.k (fun x => D.shot K n (f x))

theorem invoice (μ : Law Ω) (f : Ω → Pose E) (K : ℝ) (ha : 0 < a)
    (hl : ∀ x, 0 < μ.p x → a ≤ exp K * (f x).L ∧ exp K * (f x).L ≤ 1)
    (σ : Law Γ) (r : Γ → Bool → Ω) (hr : ∀ b, maps σ μ (fun x => r x b))
    {t : ℝ} (ht : I.T ≤ t) (hn : t ≤ n * D.low) :
    I.amount * mean σ (fun x => mark ((f (r x false)).Jump (f (r x true))
      D.radius t c C (I.δ/2))) ≤
      I.value μ f K n (t+width I.k) - I.value μ f K n (t-width I.k) := by
  refine pulse_test μ (D.law n) σ r hr I.k _ t ?_ ?_
  · intro x hx he
    have hu := hl _ ((hr false).positive hx)
    exact le_trans (by unfold amount; linarith [I.cheap])
      (D.jump_detect (fun b => f (r x b)) ha hu.1 he I.large I.pos (I.shift n t ht hn))
  intro x hx he y
  have hu := hl _ ((hr false).positive hx)
  exact D.jump_hidden _ _ (ha.le.trans hu.1) hu.2 he I.wide y

end Instrument

end SIFS

end SimilarityDimension
