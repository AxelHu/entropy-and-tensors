import SteinerMatching.Scalar

/-! One interval of the finite certificate. -/
noncomputable section
namespace SteinerMatching.Case
set_option maxHeartbeats 800000
variable {k d z W C l h b : ℝ} (m : Case k d z W C)
include m

lemma upper (hl : 0 ≤ l) (hz : l ≤ z) :
    W ≤ k*(k-2)/den d l (9/2) := by
  obtain ⟨hp, hu⟩ := den_bounds m.dim (by norm_num : (4:ℝ) ≤ 9/2) hl hz
  exact (le_div_iff₀ hp).2 ((mul_le_mul_of_nonneg_left hu
    ((sq_nonneg k).trans m.spread)).trans m.first)

lemma update (hl : 0 ≤ l) (hz : l ≤ z) (hh : z ≤ h) (hb : W ≤ b) :
    W ≤ min b (budget k d l h b) := by
  obtain ⟨hp, hu⟩ := den_bounds m.dim (by norm_num : (4:ℝ) ≤ 6) hl hz
  have hW := (sq_nonneg k).trans m.spread
  refine le_min hb ((le_div_iff₀ hp).2
    (((mul_le_mul_of_nonneg_left hu hW).trans (m.next b hb)).trans ?_))
  have hr := (radius_pos m.six (m.spread.trans hb)).le
  have hk := sub_nonneg.mpr m.six
  have h0 := m.nonneg
  gcongr

lemma e_lower (hl : l ≤ z) (hh : z ≤ h) (hu : h ≤ 1) :
    bill d h/(1-alpha k*l) ≤ bill d z/(1-alpha k*z) := by
  have hd : 0 ≤ d := by linarith [m.dim]
  have ha := alpha_bounds m.six
  have h1 : 0 < 1-alpha k*z := by
    nlinarith [m.zle,m.nonneg,mul_nonneg (sub_nonneg.mpr ha.2.le) m.nonneg]
  exact div_le_div₀ (by unfold bill; positivity) (bill_mono hd hh hu)
    h1 (sub_le_sub_left (mul_le_mul_of_nonneg_left hl ha.1) _)

lemma elimE (hl : l ≤ z) (hh : z ≤ h) (hu : h ≤ 1) :
    bill d h/(1-alpha k*l) ≤ 2*(1-1/k)-2*alpha k*l := by
  refine ((m.e_lower hl hh hu).trans m.avg).trans ?_
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hl
    (mul_nonneg (by norm_num) (alpha_bounds m.six).1)) _

lemma d_lower {c : ℝ} (hc : c ≤ factor d) (hl : l ≤ z) (hh : z ≤ h) (hu : h ≤ 1) :
    3/k*((k-6)*c*(1-h)+3*(bill d h/(1-alpha k*l))) ≤ floorD k d z := by
  have hk : 0 < k := by linarith [m.six]
  have h0 := sub_nonneg.mpr m.six
  have hd := (factor_pos (show 0 < d by linarith [m.dim])).le
  have hx := sub_nonneg.mpr hu
  unfold floorD
  rw [mul_assoc (k-6) c]
  have ht := mul_le_mul hc (sub_le_sub_left hh (1:ℝ)) hx hd
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht h0)
    (mul_le_mul_of_nonneg_left (m.e_lower hl hh hu) (by norm_num))) (by positivity)

lemma q_upper (hl : l ≤ z) : C ≤ (8-4*l)*bill d l := by
  have hd : 0 ≤ d := by linarith [m.dim]
  refine m.payment.trans (mul_le_mul (by linarith) (bill_mono hd hl
    (by linarith [m.zle])) (by unfold bill; positivity) (by linarith [m.zle]))

lemma elimA {D T : ℝ} (hD : D ≤ floorD k d z) (hT : C ≤ T) (hh : z ≤ h) :
    4*D+min 0 (5/3-16/k)*3*(k-3)*h ≤ T := by
  have hn : min 0 (5/3-16/k) * tri k ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (min_le_left _ _) (by unfold tri; linarith [m.six])
  have hj := mul_le_mul_of_nonpos_left hh hn
  unfold tri at hj
  exact le_trans (by unfold tri; linarith only [hD,hj])
    (show 4*floorD k d z+min 0 (5/3-16/k)*tri k*z ≤ T from m.centroid.trans hT)

lemma elimB {D T s : ℝ} (hD : D ≤ floorD k d z) (hT : C ≤ T) (hh : z ≤ h)
    (hb : W ≤ b) (hs : 0 < s) (hj : tri k ≤ s^2) :
    8*D-4*h*(b-k^2)-12*fee k h s+14*fee k h s^2/s ≤ T := by
  have hx := mul_le_mul (show 4*z ≤ 4*h by linarith)
    (sub_le_sub hb (le_refl (k^2)))
    (sub_nonneg.mpr m.spread) (by linarith [m.nonneg])
  linarith only [hD,hx,m.ratios h s hh hs hj,hT]

end SteinerMatching.Case
