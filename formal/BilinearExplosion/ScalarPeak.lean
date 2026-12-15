import BilinearExplosion.Chord
import BilinearExplosion.ScalarSmall

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

lemma mid_end (hl : 3 ≤ l) (hd : d ≤ (l+1)/4) :
    ceiling l d g + ((1+d)^2-(l+1))/2 ≤ cost l g - (3*l-1)*(l-3)/(32*l) := by
  have hu : 0 < l := by linarith
  have h := mul_le_mul (show (3*l-1)/4 ≤ l-d by linarith)
    (show (l-3)/4 ≤ l-3*d by linarith) (by linarith) (by linarith)
  unfold ceiling
  field_simp
  linarith only [h]

variable (p : Shape l β d s g h x y)
include p

lemma Shape.mid_win : cost l g - (3*l-1)*(l-3)/(32*l) < best l β := by
  rcases p.width with hl|hl|hl
  · by_cases hb : β = 1
    · have hh := p.csmall_win hl hb
      subst l
      linarith
    have hg : g = 0 := p.split.resolve_right (fun h => hb h.1)
    have hp := p.win
    simpa [hl,hg,cost] using hp
  · have hh := p.cfour_win hl
    subst l
    linarith
  have hu : 0 < l := by linarith
  have h : 1/7 ≤ (3*l-1)*(l-3)/(32*l) := by field_simp; nlinarith
  linarith [p.cmid hl,p.win]

lemma Shape.centre_lt : centre l β < 1 := by
  rw [centre,div_lt_iff₀ (by linarith [p.large,p.b1] : 0 < 2*(l+1-β))]
  linarith [p.large,p.b1]

theorem scalar_peak (w : Witnesses l β d s g h x y F b k K u v φ)
    (hφ : best l β ≤ φ) (hd : d ≤ (l+1)/4) :
    d = centre l β ∧ g = 0 ∧ F = 0 ∧ k = 0 := by
  let H := Real.sqrt (l+1)-1
  have hl := p.large
  have hh₀ : 0 ≤ H := sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith))
  have hh : H^2+2*H=l := by
    unfold H
    nlinarith only [Real.sq_sqrt (by linarith : 0 ≤ l+1)]
  by_cases hh' : H ≤ d
  · have hA := scalar_mid hl hh hh₀ hh' hd w.k0
    have hB := (ordinal hl p.b1 w.F1).trans p.end_cost
    linarith only [hφ,w.primal,hA,hB,mid_end (g:=g) hl hd,p.mid_win]
  have hL := scalar_low (d := d) hl hh hh₀ w.k0
  have hd₀ : 0 < d := by
    by_contra! h
    have hd₀ := h.antisymm p.nonneg
    have hF := w.F1
    rw [p.low_width hd₀] at hF
    have hF₀ := hF.antisymm w.F0
    have hb := w.primal
    rw [base,hF₀] at hb
    have hk := mul_nonneg (by linarith : 0 ≤ H-d) w.k0
    rw [hd₀] at hb hk hL
    nlinarith only [hφ,hb,hk,hL,p.win]
  have hv : 0 < d+1-y := by linarith [p.order,p.gap,p.upper]
  obtain ⟨hb,hF,hk⟩ := chord (sharp_base (d:=d) (by linarith : 2 ≤ l) p.b1) hv
    w.F0 w.F1 w.k0 (by linarith : 0 ≤ H-d) w.scalar p.last_k
    (a:=2*l-2*β-1) (by linarith only [hφ,w.primal,hL])
      (by linarith only [p.small_end hh hh₀ (le_of_not_ge hh'),p.end_cost])
  have Hc := sharp_centre (by linarith : 2 ≤ l) p.b1 hb.ge
  exact ⟨Hc,p.balanced_centre Hc,hF,(mul_eq_zero.mp hk).resolve_left (by linarith)⟩

end BilinearExplosion.Peak
end
