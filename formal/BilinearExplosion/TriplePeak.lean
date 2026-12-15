import BilinearExplosion.Chord

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

variable (w : Witnesses 2 (1/2) d s 0 1 (s/2) (s/2) F b k K u v φ)
  (hs : s = 2-d) (ha : 1/2 ≤ s) (hd : 0 ≤ d) (hφ : best 2 (1/2) ≤ φ)

include w hs ha hφ in
lemma triple_high (hh : 1/2 ≤ d) : False := by
  have hD := w.dual
  unfold dualTerm at hD
  unfold best at hφ
  rcases le_total K s with h|h
  · have hb : 2*b ≤ s*K/2 := by
      nlinarith only [w.joint,mul_le_mul_of_nonneg_left w.rank (by linarith : 0 ≤ s)]
    have he : φ ≤ (s-1/2)*(K-s) := by
      rw [show d=2-s by linarith] at hD
      nlinarith only [hD,hb,sq_nonneg K]
    nlinarith only [hφ,he,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr h)]
  have hb : 2*b ≤ s^2/2 := by
    have h0 : u+v ≤ s := by linarith [w.u1,w.v1]
    nlinarith only [w.joint,mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ s)]
  have he : φ ≤ (s-1)*(K-s)/2-K^2/24 := by
    rw [show d=2-s by linarith] at hD
    nlinarith only [hD,hb]
  rcases le_total s 1 with hy|hy
  · nlinarith only [hφ,he,sq_nonneg K,mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hy) (sub_nonneg.mpr h)]
  nlinarith only [hφ,he,sq_nonneg (K-6*(s-1)),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) (show s-3/2 ≤ 0 by linarith)]

include w hs hd hφ in
lemma triple_low (hh : d < 1/2) : d = centre 2 (1/2) ∧ F = 0 ∧ k = 0 := by
  have he : scalarTerm 2 d k ≤ -(1/2-d)*k := by
    rw [scalarTerm]
    split <;> nlinarith [sq_nonneg (k-3/2)]
  have hf := w.primal
  have hb : 0 < best 2 (1/2) := by norm_num [best]
  have hc : 0 < d := by
    by_contra! h
    have hz := h.antisymm hd
    have hF := w.F1
    have h₁ : base 2 (1/2) d = 0 := by simp [hz,base]
    have h₂ : cap 2 d 0 = 0 := by simp [hz,cap]
    nlinarith only [he,hF,h₁,h₂,hf,hφ,hb,mul_nonneg (sub_nonneg.mpr hh.le) w.k0]
  have hν : 0 < d+1-s/2 := by linarith
  have hz : (d+1-s/2)*d ≤ 2*cap 2 d 0 := by rw [cap,hs]; linarith
  have hx : base 2 (1/2) d+2*cap 2 d 0-(1/2-d)*d < best 2 (1/2) := by
    unfold base cap best; nlinarith
  have ht : best 2 (1/2) ≤ base 2 (1/2) d + 2*F - (1/2-d)*k := by linarith
  obtain ⟨hc,hF,hk⟩ := chord (sharp_base le_rfl (by norm_num : (1/2:ℝ)≤1))
    hν w.F0 w.F1 w.k0 (sub_nonneg.mpr hh.le) w.scalar hz ht hx
  exact ⟨sharp_centre le_rfl (by norm_num) hc.ge,hF,(mul_eq_zero.mp hk).resolve_left (by linarith)⟩

include w hs ha hd hφ in
theorem triple_peak : d = centre 2 (1/2) ∧ F = 0 ∧ k = 0 := by
  rcases lt_or_ge d (1/2) with hh|hh
  · exact triple_low w hs hd hφ hh
  exact (triple_high w hs ha hφ hh).elim

end BilinearExplosion.Peak
end
