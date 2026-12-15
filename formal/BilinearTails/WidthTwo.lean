import BilinearTails.BalancedDual

noncomputable section
namespace BilinearTails.Window

variable {l β d s F b k K f x z p φ u w h : ℝ}


open BilinearExplosion.Peak

lemma tri_scalar (hd : 0 < d) (hd' : d ≤ 1/2) (hk : k ≤ 2)
    (hF : 0 ≤ F) (hF' : 4*F ≤ 3*d^2) (hF'' : 4*F ≤ 3*d*k)
    (hp : φ ≤ fval 2 β d + (3-2*β)*F + scalarTerm 2 d k) :
    φ ≤ fval 2 β d ∨ 2*φ ≤ -(1/2-β)*d*(2-d) := by
  rw [scalarTerm,if_pos hk] at hp
  unfold fval at *
  let A := (3-2*β)*3*d-4*(1/2-d)
  have a : (φ - (β*d - (2+1-β)*d^2))*(3*d) ≤ A*F := by
    unfold A
    have h := mul_le_mul_of_nonneg_left hF'' (sub_nonneg.mpr hd')
    have e := mul_nonneg (sq_nonneg k) hd.le
    have v := mul_le_mul_of_nonneg_right hp hd.le
    linarith only [h,e,v]
  rcases le_total A 0 with h|h
  · exact Or.inl (sub_nonpos.mp (nonpos_of_mul_nonpos_left (a.trans
      (mul_nonpos_of_nonpos_of_nonneg h hF)) (by positivity)))
  right
  have e := a.trans (mul_le_mul_of_nonneg_left (show F ≤ 3*d^2/4 by linarith) h)
  unfold A at e
  apply le_of_mul_le_mul_right _ hd
  linarith only [e]

lemma tri_dual (hs : 1/2 ≤ s) (hs' : s ≤ 3/2) (hβ : β ≤ 1/2)
    (hb : 4*b ≤ s*K) (hb' : 4*b ≤ s^2)
    (hp : φ ≤ -s*(s-β) + (3-2*β)*b + dualTerm 2 (2-s) K) :
    2*φ ≤ -(1/2-β)*s*(2-s) := by
  unfold dualTerm at hp
  have c : -s*(s-1/2)+2*b+K*(s-1)/2-K^2/24 ≤ 0 := by
    rcases le_total K s with h|h
    · linarith only [hb,sq_nonneg K,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
    rcases le_total s 1 with h'|h'
    · linarith only [hb',sq_nonneg K,mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]
    linarith only [hb',sq_nonneg (K-6*(s-1)),mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hs')]
  linarith only [hp,c,mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hβ)]

lemma tri_end (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hβ : β ≤ 0)
    (hK : 0 ≤ K) (hb' : 4*b ≤ s^2)
    (hp : φ ≤ -s*(s-β) + (3-2*β)*b + dualTerm 2 (2-s) K) :
    φ ≤ -(s^2)/4 := by
  unfold dualTerm at hp
  have e := mul_nonneg hK (show 0 ≤ 1-s by linarith)
  linarith only [hp,hb',e,mul_nonneg (neg_nonneg.mpr hβ)
    (show 0 ≤ s-2*b by nlinarith only [mul_nonneg hs (show 0 ≤ 2-s by linarith),hb']),
    sq_nonneg K]


end BilinearTails.Window
end
