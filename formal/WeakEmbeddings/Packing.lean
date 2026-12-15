import WeakEmbeddings.World
import AffineEmbeddings.Colors

/-! Packing at a fixed geometric sequence of scales by iterating a single finite palette. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}


variable {Ω : Type*}

def Packs (m : World E F A) (D : ℝ) (C : ℕ) : Prop :=
  0 < C ∧ ∀ {n : ℕ} {r : ℝ}, 0 < r → ∀ (S : Finset Ω) (f : Ω → F),
     (∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ D*r) →
     (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r*m.α^n ≤ dist (f x) (f y)) → #S ≤ C^(n+1)

lemma packs [FiniteDimensional ℝ F] (m : World E F A) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℕ, m.Packs (Ω:=Ω) D C := by
  obtain ⟨c,C,hc,he⟩ := coloring (isCompact_closedBall (0:F) D)
    (lt_min (mul_pos hD m.ap) (by norm_num : (0:ℝ) < 1/2))
  refine ⟨#C,card_pos.mpr ⟨c 0,hc _ (Metric.mem_closedBall.mpr (by simp [hD.le]))⟩,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hr S f h₁ h₂
    rcases S.eq_empty_or_nonempty with hs|⟨z,hz⟩
    · simp [hs]
    let g := fun x => r⁻¹ • (f x - f z)
    have hG (x) (hx : x ∈ S) : g x ∈ Metric.closedBall 0 D := by
      rw [Metric.mem_closedBall,dist_zero_right]
      unfold g
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,← dist_eq_norm,
        inv_mul_le_iff₀ hr,mul_comm]
      exact h₁ x hx z hz
    have hmap (x) (hx : x ∈ S) : c (g x) ∈ C := hc _ (hG _ hx)
    have hd (x) (hx : x ∈ S) (y) (hy : y ∈ S) (h : c (g x) = c (g y)) :
        dist (f x) (f y) ≤ r*min (D*m.α) (1/2) := by
      have ha := he _ (hG x hx) _ (hG y hy) h
      unfold g at ha
      rwa [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr hr).le,dist_sub_right,
        inv_mul_le_iff₀ hr] at ha
    rw [show #S = ∑ _ ∈ S, (1:ℕ) by simp,← sum_fiberwise_of_maps_to hmap,
      pow_succ',← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a _
    simp only [sum_const,nsmul_eq_mul,mul_one]
    cases n with
    | zero =>
      rw [pow_zero]
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      by_contra h
      have hb := (h₂ x hx y hy h).trans ((hd x hx y hy (hx'.trans hy'.symm)).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le))
      rw [pow_zero] at hb
      linarith
    | succ n =>
      refine ih n (Nat.lt_succ_self _) (mul_pos hr m.ap) _ f ?_ ?_
      · intro x hx y hy
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        obtain ⟨hy,hy'⟩ := mem_filter.mp hy
        apply (hd x hx y hy (hx'.trans hy'.symm)).trans
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le
      · intro x hx y hy hn
        rw [mul_assoc,← pow_succ']
        exact h₂ x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hn

end World
end WeakEmbeddings
