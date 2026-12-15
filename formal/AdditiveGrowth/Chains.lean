import AdditiveGrowth.Stable

/-! The uniformly disconnected case. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chainBound (Y : Set E) (L : ℝ) :=
  ∀ (g : ℕ → E) (n : ℕ) (r : ℝ), 0 < r →
    (∀ i ≤ n, g i ∈ Y) → (∀ i < n, dist (g i) (g (i+1)) ≤ r) →
      dist (g 0) (g n) ≤ L*r

lemma chainBound.avoids {Y : Set E} {L : ℝ} (h : chainBound Y L)
    {m : ℕ} (hm : 2*L+1 ≤ (m:ℝ)) : avoids Y m (1/4) := by
  by_contra h'
  unfold AdditiveGrowth.avoids at h'
  push Not at h'
  obtain ⟨b,_,v,hv,hg⟩ := h'
  choose f hf hd using hg
  have hv' := norm_pos_iff.mpr hv
  let g (i : ℕ) := if h : i ≤ m then f i h else b
  have hh (i : ℕ) (hi : i ≤ m) : dist (b+i • v) (g i) ≤ (1/4)*‖v‖ := by
    rw [show g i = f i hi from dif_pos hi]
    exact hd i hi
  have hm' : dist (g 0) (g m) ≤ L*(2*‖v‖) := by
    apply h _ _ _ (by positivity)
    · intro i hi
      rw [show g i = f i hi from dif_pos hi]
      exact hf i hi
    · intro i hi
      have hl := dist_triangle4 (g i) (b+i • v) (b+(i+1) • v) (g (i+1))
      have he : dist (b+i • v) (b+(i+1) • v) = ‖v‖ := by
        rw [dist_add_left,succ_nsmul,dist_self_add_right]
      rw [dist_comm (g i) (b+i • v),he] at hl
      linarith only [hl,hh i hi.le,hh (i+1) hi,hv']
  have ht := dist_triangle4 (b+0 • v) (g 0) (g m) (b+m • v)
  have he : dist (b+0 • v) (b+m • v) = m * ‖v‖ := by
    rw [dist_add_left,zero_smul,dist_zero_left,← Nat.cast_smul_eq_nsmul ℝ,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [he,dist_comm (g m) (b+m • v)] at ht
  linarith only [ht,hh 0 (Nat.zero_le _),hh m le_rfl,hm',hv',mul_le_mul_of_nonneg_right hm hv'.le]

end AdditiveGrowth
