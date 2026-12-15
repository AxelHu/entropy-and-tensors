import SecondTransition.Profile

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

def radial (p : ℝ) (h : ℕ) (β w : ℝ) :=
  (β*(1-w)-1)*(1-price p h w)-p*terms w h

lemma radial_one (h : ℕ) (β w : ℝ) : radial 1 h β w = profit h β w := by
  rw [radial,price_one,one_mul,profit_identity]

lemma shrink_price {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ w)
    (hw' : w ≤ 1) (hp : 0 ≤ p) (hs : 1-w = B*(1-y)) (h : ℕ) :
    B*price p h y ≤ price p h w := by
  have ht := mul_le_mul_of_nonneg_left (multiplier_mono hy hy' h)
    (mul_nonneg hp (sub_nonneg.mpr hw'))
  rw [price,price,tax_split,tax_split]
  rw [hs] at ht ⊢
  linarith only [ht]

lemma paid_point (hh : 2 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hb : B ≤ 1) (ht : B ≤ β*(1-w)) (hR : 0 < rent p h w B) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ w ∧ 1-w=B*(1-y) ∧ 1 ≤ β*(1-y) ∧
      0 < B ∧ 0 < 1-price p h y ∧
      β*rent p h w B - B*tariff p h w B ≤ B^2*radial p h β y := by
  have ha : 0 < max 0 (B-price p h w) := pos_of_mul_pos_right hR (sub_nonneg.mpr hw')
  have hh' : price p h w < B := by
    rcases lt_max_iff.mp ha with t | t
    · exact False.elim (lt_irrefl _ t)
    exact sub_pos.mp t
  have hu : 1-w < B := (price_floor hh hw hw' hp).trans_lt hh'
  have hB : 0 < B := (sub_nonneg.mpr hw').trans_lt hu
  let y := 1-(1-w)/B
  have hy : 0 ≤ y := sub_nonneg.mpr ((div_le_iff₀ hB).mpr (by linarith only [hu]))
  have hy' : y ≤ w := by
    unfold y
    rw [sub_le_comm]
    exact (le_div_iff₀ hB).mpr (mul_le_of_le_one_right (sub_nonneg.mpr hw') hb)
  have hs : 1-w = B*(1-y) := by
    unfold y
    rw [sub_sub_cancel,mul_div_cancel₀ _ hB.ne']
  have hu' : 1 ≤ β*(1-y) := by
    apply le_of_mul_le_mul_left _ hB
    rw [mul_one,mul_left_comm,←hs]
    exact ht
  have hc := shrink_price hy hy' hw' hp hs h
  have hA : 0 < 1-price p h y := sub_pos.mpr (lt_of_mul_lt_mul_left
    (by rw [mul_one]; exact hc.trans_lt hh') hB.le)
  refine ⟨y,hy,hy',hs,hu',hB,hA,?_⟩
  unfold rent tariff radial
  rw [max_eq_right (sub_nonneg.mpr hh'.le)]
  have hg : B-price p h w ≤ B*(1-price p h y) := by linarith only [hc]
  have hl : B * terms y h ≤ terms w h :=
    (mul_le_of_le_one_left (terms_nonneg h hy) hb).trans (terms_mono h hy hy')
  rw [hs] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left hl (mul_nonneg hB.le hp)]


end SecondTransition
end
