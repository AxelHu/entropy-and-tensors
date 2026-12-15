import SimilarityDimension.PriceGrowth

/-! The threshold and the tail length are auxiliary: every requested word length has a cheap nested pair. -/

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

omit [FiniteDimensional ℝ E] in
lemma long_enough (x : ℝ) : ∃ N : ℕ, x ≤ N*D.low := by
  obtain ⟨N,hN⟩ := exists_nat_gt (x/D.low)
  exact ⟨N,(div_le_iff₀ D.low_pos).mp hN.le⟩

variable {k : ℕ} [NeZero k]

theorem meter_window {ε : ℝ} (he : 0 < ε) (k : ℕ) [NeZero k] :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ M : ℕ,
      ∃ (N n : ℕ) (K t : ℝ) (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low),
      T ≤ t ∧ t ≤ 3*T ∧ t ≤ n*D.low ∧
      D.stageMeter h₁ h₂ k n (t+width k) - D.stageMeter h₁ h₂ k n (t-width k) ≤ ε := by
  let w := width k
  have hw : 0 < w := width_pos k
  let a := ε / (12*w)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,hC⟩ := D.meter_growth ha
  refine ⟨max (2*w) (C/a),fun T hT M => ?_⟩
  rw [max_le_iff,div_le_iff₀ ha] at hT
  let K := M*D.high
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) D.high_pos.le
  obtain ⟨N,hN⟩ := D.long_enough (K+2*D.high)
  obtain ⟨l,hl⟩ := D.long_enough (3*T+K)
  let n := N+M+1+l
  have hn : 3*T+K ≤ n*D.low :=
    hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold n;omega)) D.low_pos.le)
  have h₁ : M*D.high ≤ K := le_rfl
  have hh (s : ℝ) (hs : T ≤ s) (hu : s ≤ 3*T) :
      D.stageMeter h₁ hN k n s - D.stageMeter h₁ hN k n T ≤ ε/(6*w)*s := by
    refine (hC (k:=k) h₁ hN (by unfold n; omega) T s (by linarith [hT.1]) hs (by linarith)).trans ?_
    rw [show ε/(6*w) = 2*a by unfold a;ring]
    nlinarith [hT.2]
  obtain ⟨t,ht,hu,hit⟩ := cheap_window _ hw hT.1 hh he
  exact ⟨N,n,K,t,h₁,hN,ht,hu,by linarith,hit⟩

end SIFS

end SimilarityDimension
