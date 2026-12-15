import SimilarityDimension.StageCost
import SimilarityDimension.Increment

/-! Uniformly sublinear information gain over a factor-of-three window, and selection of an inexpensive nested pair. -/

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

variable {N M k : ℕ} {t K : ℝ}
  (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low)

def stageMeter (k : ℕ) [NeZero k] (n : ℕ) :=
  meter (D.stopping h₁ h₂).law (D.law n) k (fun z => D.shot K n (D.stage z))

lemma zero_depth (n : ℕ) : D.depthH 0 n ≤ cellFee E (2*D.radius) := by
  have he := D.scan_bound n 1 0 (le_refl (0:ℝ))
  have hi : (D.scan 1 0 0 ⊥ : W A n → Label E) = D.observe 0 := funext (D.scan_id _)
  rw [hi] at he
  exact he

theorem meter_growth {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, ∀ {M N n k : ℕ} [NeZero k]
    {K : ℝ} (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low),
    N+M+1 ≤ n → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t+K ≤ n*D.low →
    D.stageMeter h₁ h₂ k n t - D.stageMeter h₁ h₂ k n s ≤ ε*t+C := by
  obtain ⟨r,_,hr⟩ := D.depth_floor (show D.dim-ε/2 < D.dim by linarith)
  obtain ⟨q,_,hq⟩ := D.increment (show 0 < ε/2 by positivity)
  refine ⟨r+2*q+2*D.passFee+cellFee E (2*D.radius),?_⟩
  intro M N n k _ K h₁ h₂ hn s t hs hst ht
  have hK := (mul_nonneg (Nat.cast_nonneg _) D.high_pos.le).trans h₁
  have h₃ := hq n (s+K) (t-s) (sub_nonneg.mpr hst) (by linarith)
  have h₄ := hq n 0 s hs (by linarith)
  rw [show s+K+(t-s) = t+K by ring] at h₃
  rw [zero_add] at h₄
  unfold stageMeter
  linarith [hr n t (hs.trans hst) (by linarith),
    (abs_le.mp (D.stage_meter h₁ h₂ k hn ht)).2,
    (abs_le.mp (D.stage_meter h₁ h₂ k hn (t:=s) (by linarith))).1,
    D.zero_depth n]

end SIFS


lemma cheap_window (f : ℝ → ℝ) {T w ε : ℝ} (hw : 0 < w) (hT : 2*w ≤ T)
    (h : ∀ s, T ≤ s → s ≤ 3*T → f s - f T ≤ ε / (6*w)*s) (he : 0 < ε) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ 3*T ∧ f (t+w) - f (t-w) ≤ ε := by
  let m := ⌊T/(2*w)⌋₊+1
  have ht : 0 < T := by linarith
  have hl : T < m*(2*w) := (div_lt_iff₀ (by positivity)).mp (by
    unfold m;push_cast;exact Nat.lt_floor_add_one _)
  have hu : m*(2*w) ≤ 2*T := by
    have hh := (le_div_iff₀ (by positivity)).mp
      (Nat.floor_le (show 0 ≤ T/(2*w) by positivity))
    unfold m
    push_cast
    linarith
  by_contra! hb
  let g (i : ℕ) := f (T+i*(2*w))
  have ha (i : ℕ) (hi : i ∈ range m) : ε ≤ g (i+1) - g i := by
    have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      (show i+1 ≤ m from mem_range.mp hi)) (by positivity : 0 ≤ 2*w)
    unfold g
    push_cast at hi' ⊢
    have hh := hb (T+i*(2*w)+w) (by have := Nat.cast_nonneg (α:=ℝ) i; nlinarith)
      (by linarith)
    rw [add_sub_cancel_right,show T+i*(2*w)+w+w = T+(i+1)*(2*w) by ring] at hh
    exact hh.le
  have hc := sum_le_sum ha
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub] at hc
  simp only [g,Nat.cast_zero,zero_mul,add_zero] at hc
  have hd := hc.trans (h _ (by linarith) (by linarith))
  field_simp at hd
  nlinarith [mul_lt_mul_of_pos_right hl he]

end SimilarityDimension
