import SteinerMatching.Compare
import Mathlib.Algebra.Ring.Parity

/-! Complete the small and large triple cases. -/
noncomputable section
namespace SteinerMatching
set_option maxHeartbeats 1100000

theorem Small.no_tree {k d : ℕ} {z W C : ℝ} (hk : 6 ≤ k) (m : Case k d z W C)
    {l h : ℚ} (hl : 0 ≤ (l:ℝ)) (hz : (l:ℝ) ≤ z) (hh : z ≤ (h:ℝ)) (hu : (h:ℝ) ≤ 1)
    (n : ℕ) : tree k d l h n ≠ true := by
  induction n generalizing l h with
  | zero => exact no_leaf hk m hl hz hh hu
  | succ n ih =>
    rw [ne_eq, tree, Bool.or_eq_true, Bool.and_eq_true]
    rintro (hc|⟨h₁,h₂⟩)
    · exact no_leaf hk m hl hz hh hu hc
    by_cases ha : z ≤ (((l+h)/2 : ℚ):ℝ)
    · exact ih hl hz ha (by push_cast; linarith) h₁
    · exact ih (by push_cast; linarith) (le_of_not_ge ha) hh hu h₂

lemma bill_factor {d : ℝ} (hd : 0 ≤ d) (z : ℝ) :
    bill d z = (factor d*(1-z))^2 := by rw [mul_pow, factor_sq hd]; rfl

lemma large_factor {k d z : ℝ} (hk : 24 ≤ k) (hd : 3 ≤ d)
    (hd' : d ≤ k-2) (hz : 0 ≤ z) :
    (2*k-9)*(factor d*(1-z)) < 3*(k-6) := by
  have h₁ : (2*k-9)*factor d < 3*(k-6) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by linarith)
    rw [mul_pow,factor_sq (by linarith),← mul_div_assoc]
    apply (div_lt_iff₀ (by linarith : 0 < d+1)).2
    have hn : 0 < k^2-29*k+126 := by nlinarith
    have hk' : 0 < k := by linarith
    have hm : (2*k-9)^2*2*(k-2) < (3*(k-6))^2*(k-1) := by
      linarith only [mul_pos hk' hn]
    have hm' := mul_lt_mul_of_pos_right hm (by linarith : 0 < d+1)
    have hw : d*(k-1) ≤ (k-2)*(d+1) := by linarith
    have hr := mul_le_mul_of_nonneg_left hw (show 0 ≤ (2*k-9)^2*2 by positivity)
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ k-1)
    linarith only [hm',hr]
  have ho := factor_pos (show 0 < d by linarith)
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (by linarith) ho.le) (by linarith)).trans_lt h₁

lemma Case.large {k d z W C : ℝ} (m : Case k d z W C)
    (hk : 24 ≤ k) (hd : d ≤ k-2) : False := by
  have hv := large_factor hk m.dim hd m.nonneg
  have hkp : 0 < k := by linarith
  have hdp : 0 < d := by linarith [m.dim]
  have hzp : 0 < 1-z := by linarith [m.zle]
  have ha := alpha_bounds m.six
  have hu : 0 < 1-alpha k*z := by
    nlinarith [m.zle,m.nonneg,mul_nonneg (sub_nonneg.mpr ha.2.le) m.nonneg]
  have h0 : 0 ≤ bill d z := by unfold bill; positivity
  have hw : bill d z ≤ bill d z/(1-alpha k*z) :=
    (le_div_iff₀ hu).2 (mul_le_of_le_one_right h0
      (sub_le_self _ (mul_nonneg ha.1 m.nonneg)))
  have hp : 8*bill d z < 4*floorD k d z := by
    have hv' := mul_lt_mul_of_pos_right hv (mul_pos (factor_pos hdp) hzp)
    unfold floorD
    rw [← mul_assoc, ← mul_div_assoc,div_mul_eq_mul_div]
    apply (lt_div_iff₀ hkp).2
    rw [bill_factor hdp.le] at hw ⊢
    linarith only [hv',hw]
  have hq : 0 ≤ 5/3-16/k := sub_nonneg.mpr ((div_le_iff₀ hkp).2 (by linarith))
  have hc := m.centroid
  rw [min_eq_left hq,zero_mul,zero_mul,add_zero] at hc
  linarith only [m.payment,hc,hp,mul_nonneg h0 m.nonneg]

theorem no_triple {k d : ℕ} {z W C : ℝ} (m : Case k d z W C)
    (hk : Even k) (hd : d+2 ≤ k) : False := by
  have h₁ : 6 ≤ k := by exact_mod_cast m.six
  have h₂ : 3 ≤ d := by exact_mod_cast m.dim
  by_cases h : 24 ≤ k
  · apply m.large (by exact_mod_cast h)
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hd)
  obtain ⟨b,hb⟩ := hk
  have hu := List.all_eq_true.mp Small.grid_eq (b-3) (List.mem_range.mpr (by omega))
  rw [show 2*(b-3)+6=k by omega] at hu
  have hv := List.all_eq_true.mp hu (d-3) (List.mem_range.mpr (by omega))
  rw [show d-3+3=d by omega] at hv
  exact Small.no_tree h₁ m (l:=0) (h:=5/18) (by norm_num)
    (by simpa using m.nonneg) (by push_cast; exact m.zle)
    (by norm_num) 10 hv

end SteinerMatching
