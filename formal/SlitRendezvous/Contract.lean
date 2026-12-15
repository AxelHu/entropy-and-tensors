import SlitRendezvous.Recovery

/-! Strict contraction of the six atomic charges, uniformly over a larger parameter box. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1000000
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]


structure Scale (L b c : ℝ) : Prop where
  length : L ≤ 11/10
  lp : 0 ≤ L
  bp : 0 < b
  cp : 0 < c
  small : b ≤ c^2
  thin : c ≤ 3/100

variable {L b c : ℝ}
namespace Scale

theorem table (hb : b ∈ Icc (1/10^10 : ℝ) (5/10^9))
    (hc : c ∈ Icc (8168/10^7 : ℝ) (8171/10^7)) (hl : L ∈ Icc (0:ℝ) (11/10)) :
    Scale L b c := by
  obtain ⟨h₁,h₂⟩ := hb
  obtain ⟨h₃,h₄⟩ := hc
  refine ⟨hl.2,hl.1,by linarith,by linarith,?_,by linarith⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h₃)
    (show 0 ≤ c + 8168/(10:ℝ)^7 by linarith)]

lemma sin_lower (h : Scale L b c) : 3/8*b ≤ |Real.sin (b/2)| := by
  have h₁ : 0 < b/2 := by linarith [h.bp]
  have h₂ : b/2 ≤ 1 := by nlinarith [h.small, h.cp,h.thin]
  have h₃ : (b/2)^3 ≤ b/2 := by
    have := mul_le_mul_of_nonneg_right
      (show (b/2)^2 ≤ 1 by nlinarith) h₁.le
    nlinarith
  exact le_trans (by linarith [Real.sin_gt_sub_cube h₁ h₂]) (le_abs_self _)

lemma tail (h : Scale L b c) : 21/100*b^2/c^2 ≤ 21/100*b := by
  have hb := h.bp
  rw [div_le_iff₀ (pow_pos h.cp 2)]
  nlinarith [mul_le_mul_of_nonneg_left h.small hb.le]

theorem contract (h : Scale L b c) {P F V W : ℝ}
    (hv : 0 ≤ V) (hw : 0 ≤ W) (hf : 0 ≤ F)
    (h₁ : V ≤ 102/100*P + 3*b*W)
    (h₂ : F ≤ 2/3*P + L/8*V + L*b*W)
    (h₃ : P ≤ F + (21/100*b^2/c^2)*W)
    (h₄ : |Real.sin (b/2)| * W ≤ c/2*F + 21/100*b*W) :
    W = 0 ∧ P = 0 ∧ V = 0 := by
  have hb := h.bp
  have hw' : 0 ≤ b*W := mul_nonneg hb.le hw
  have h₂' : F ≤ 2/3*P + (11/10)/8*V + (11/10)*b*W := by
    linarith [mul_le_mul_of_nonneg_right h.length hv,mul_le_mul_of_nonneg_right h.length hw']
  have h₃' := h₃.trans (add_le_add_right (mul_le_mul_of_nonneg_right h.tail hw) F)
  have h₄' : 3/8*b*W ≤ (3/100)/2*F + 21/100*b*W := by
    linarith [mul_le_mul_of_nonneg_right h.thin hf,mul_le_mul_of_nonneg_right h.sin_lower hw]
  have ht : P ≤ 9*(b*W) := by linarith
  have hF : F ≤ 10*(b*W) := by linarith
  have hw₀ : b*W = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hw₀).resolve_left hb.ne',by linarith,by linarith⟩

end Scale

variable {Y : Type*} [MeasurableSpace Y]
variable {m : Measure Ω} {n : Measure Y} [IsFiniteMeasure m] [IsFiniteMeasure n]
variable {q : Charges}

theorem Recovery.zero (r : Recovery m n L b c q) (h : Scale L b c) :
    (∀ i, q i = 0) ∧ n.real univ = 0 ∧ (∀ j, r.v j = 0) := by
  obtain ⟨hu,hp,hv⟩ := h.contract (weight_nn _) (weight_nn _) (mass_nn _ _)
    r.vertex.bound r.smooth.bound r.central_bound r.endpoint_bound
  exact ⟨weight_eq_zero hu,hp,weight_eq_zero hv⟩
