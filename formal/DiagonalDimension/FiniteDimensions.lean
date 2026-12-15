import DiagonalDimension.GridPair
import DiagonalDimension.Exceptional

/-! Joint high-probability small-ball and covering estimates bracketing the dimension. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

structure Sandwich (R : ℕ) (U : Finset (W A n)) (r a b : ℝ) : Prop where
  small : ∀ x ∈ U, ∀ i, |D.L x i| ≤ Real.exp (-r)
  mass : ∀ z, (D.law n).mass (U.filter (D.cluster R r z)) ≤ Real.exp (-a)
  count : ((U.image (D.anchor r)).card:ℝ) ≤ rectFee I R * Real.exp b

variable [LinearOrder I]

theorem blocks (sep : D.Separate) (hm : Monotone D.chi) {a b : ℝ}
    (ha : a < D.dim) (hb : D.dim < b) :
    ∃ (h : ℕ) (hp : 0 < h) (M : ℕ) (C d α β : ℝ), 0 < C ∧ 0 < d ∧ a*d < α ∧ β < b*d ∧
      ∀ n : ℕ, 0 < n → ∃ U : Finset (W (W A h) (n*M)),
        lost ((D.group hp).law (n*M)) U ≤ C/n ∧
        (D.group hp).Sandwich D.radius U (n*d) (n*α) (n*β) := by
  obtain ⟨L,_,h₁,h₂⟩ := D.choose_depth ha hb
  obtain ⟨M,hM,h₃⟩ := D.long_enough L
  obtain ⟨h,H⟩ := D.prepare hM
  obtain ⟨C,hC,h₄⟩ := (D.group H.pos).exceptional M
  refine ⟨h,H.pos,M,C,H.depth L,H.alpha L,H.beta L,hC,H.positive,?_,?_,fun n hn => ?_⟩
  · unfold Ready.depth Ready.alpha
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left h₁ (Nat.cast_pos.mpr H.pos)
  · unfold Ready.depth Ready.beta
    rw [mul_left_comm b]
    exact mul_lt_mul_of_pos_left h₂ (Nat.cast_pos.mpr H.pos)
  · have hn' : (n:ℝ) ≤ n*h := le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast H.pos)
    refine ⟨H.regular L n,?_,?_,?_,?_⟩
    · exact h₄ n hn (D.stage L M n) (D.cores (D.stage L M n)) ((n:ℝ)*h) hn'
    · exact fun _ hx => H.small h₃ n hx
    · exact H.low_total h₃ n hm
    · exact H.high_total h₃ n hm sep

end DIFS

end DiagonalDimension
