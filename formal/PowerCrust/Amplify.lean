import PowerCrust.Zoom

/-! Each occurrence of the second letter can amplify a pre-existing positive gap. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

lemma tolerance {s c u : ℝ} (hs : 0 < s) (hsc : s < c)
    (hc : c < 1) (hu : 0 < u) :
    ∃ δ > 0, δ < u^2 ∧ (s*u)^2 + δ ≤ s*c*(u^2-δ) := by
  have hcs := sub_pos.mpr hsc
  let δ := (c-s) * s * u^2 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h1 := mul_lt_one_of_nonneg_of_lt_one_left hs.le (hsc.trans hc) hc.le
  have h2 : (c-s)*s < 1 := mul_lt_one_of_nonneg_of_lt_one_left
    (sub_pos.mpr hsc).le (by linarith) (hsc.trans hc).le
  refine ⟨δ,hδ,?_,?_⟩
  · have hh := mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hu)
    dsimp [δ]
    linarith [sq_pos_of_pos hu]
  · have hh := mul_le_mul_of_nonneg_right h1.le hδ.le
    dsimp [δ] at *
    linarith

/-- Finite iteration, without any quantitative claim about the length
needed to achieve the improved ratio. -/
lemma boost (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : a/b < c) (hc' : c < 1) (m : ℕ) :
    ∃ (l : ℕ) (W : E → E) (u : ℝ), Block l W ∧ 0 < u ∧ u ≤ p^(4*l)*b ∧
    (∀ z ∈ K, Q z ≤ a → Q (W z) ≤ a/b*c^m*u) ∧
    (∀ z ∈ K, b ≤ Q z → u ≤ Q (W z)) := by
  induction m with
  | zero =>
    refine ⟨0,id,b,Block.empty,hb,by simp,?_,fun _ _ h => h⟩
    intro z _ hz
    rw [pow_zero,mul_one,div_mul_cancel₀ _ hb.ne']
    exact hz
  | succ m ih =>
    obtain ⟨l,W,u,hw,hu,hu',hl,hr⟩ := ih
    let s := a/b*c^m
    have h0 : 0 < a/b := by positivity
    have hp := h0.trans hc
    have hs : 0 < s := by dsimp [s];positivity
    have hsc : s < c :=
      (mul_le_of_le_one_right h0.le (pow_le_one₀ hp.le hc'.le)).trans_lt hc
    obtain ⟨δ,hδ,hd,hs'⟩ := tolerance hs hsc hc' hu
    obtain ⟨k,hk⟩ := square_zoom δ hδ
    have hscl := pw (4*(k+1))
    have hpw : p^(4*l)*b ≤ 1 := (mul_le_of_le_one_right (pw _).le hb').trans (pu _)
    refine ⟨l+k+1,run k ∘ W,p^(4*(k+1))*(u^2-δ),hw.extend k,
      mul_pos hscl (sub_pos.mpr hd),?_,?_,?_⟩
    · rw [show 4 * (l+k+1) = 4*(k+1)+4*l by omega,pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hu'.trans hpw]) hscl.le
    · intro z hz he
      have hl' := pow_le_pow_left₀ (Qbound (K_sub (hw.maps hz))).1 (hl z hz he) 2
      have he' := (show (Q (W z))^2 + δ ≤ (s*u)^2+δ by linarith).trans hs'
      rw [pow_succ,←mul_assoc]
      exact ((hk _ (hw.maps hz)).2.trans
        (mul_le_mul_of_nonneg_left he' hscl.le)).trans_eq (by dsimp [s];ring)
    · intro z hz he
      have hr' := pow_le_pow_left₀ hu.le (hr z hz he) 2
      exact (mul_le_mul_of_nonneg_left (show u^2-δ ≤ (Q (W z))^2-δ by linarith)
        hscl.le).trans (hk _ (hw.maps hz)).1
end

end PowerCrust
