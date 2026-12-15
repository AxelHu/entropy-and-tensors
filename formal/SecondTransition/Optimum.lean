import SecondTransition.Critical
import SecondTransition.Curvature
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

structure Peak (h : ℕ) (β z : ℝ) : Prop where
  pos : 0 < z
  one : z < 1
  winning : 0 < profit h β z
  bounds : ∀ y : ℝ, 0 ≤ y →
    profit h β z * (y-z)^2 ≤ profit h β z - profit h β y

lemma contact_wins (hh : 2 ≤ h) (hb : critical h < β) :
    0 < profit h β (contact h) := by
  have h0 := (div_lt_iff₀ (contact_rate hh).1).mp hb
  change 0 < β*output h (contact h)-(h+1)*contact h^h
  rw [output_self h (contact_spec hh).1,←mul_assoc]
  exact sub_pos.mpr (mul_lt_mul_of_pos_right h0 (pow_pos (contact_spec hh).1 _))

theorem peak_exists (hh : 2 ≤ h) (hb : critical h < β) :
    ∃ z : ℝ, contact h < z ∧ Peak h β z := by
  obtain ⟨h0,h1,h2⟩ := contact_spec hh
  have hn : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hβ : 0 < β := hn.trans ((critical_gt hh).trans hb)
  have ha : 0 < station h β (contact h) := by
    unfold station
    rw [h2,sub_self,mul_zero,sub_zero]
    exact mul_pos hn (contact_wins hh hb)
  have hd : station h β 1 < 0 := by
    unfold station profit
    rw [one_pow]
    linarith only [hn,hβ,sq_nonneg (h:ℝ)]
  have hc : Continuous (station h β) := by
    unfold station profit
    fun_prop
  obtain ⟨z,⟨hlo,hhi⟩,hs⟩ := intermediate_value_Icc' h1.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (station h β 1) (station h β (contact h)) from ⟨hd.le,ha.le⟩)
  have hl : contact h < z := hlo.lt_of_ne (by intro he; rw [he,hs] at ha;exact lt_irrefl _ ha)
  have hu : z < 1 := hhi.lt_of_ne (by intro he; rw [←he,hs] at hd;exact lt_irrefl _ hd)
  have hz := h0.trans hl
  have hw : 0 < profit h β z := by
    have h3 : (h:ℝ)-1 < h*z^h := by
      rw [←h2]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hl h0.le (by omega)) hn
    have h4 := mul_pos (mul_pos hβ hz) (sub_pos.mpr h3)
    unfold station at hs
    apply pos_of_mul_pos_right _ hn.le
    linarith only [hs,h4]
  exact ⟨z,hl,hz,hu,hw,fun _ hw' => profit_gap hh hβ.le hz hu.le hs hw.le hw'⟩

variable {z : ℝ}

lemma Peak.upper (T : Peak h β z) (hw : 0 ≤ w) :
    profit h β w ≤ profit h β z := by
  exact sub_nonneg.mp ((mul_nonneg T.winning.le (sq_nonneg _)).trans (T.bounds w hw))

lemma Peak.unique (T : Peak h β z) (hw : 0 ≤ w) (he : profit h β z ≤ profit h β w) :
    w = z := by
  have hl := T.bounds w hw
  by_contra! hp
  linarith only [he,hl,mul_pos T.winning (sq_pos_of_ne_zero (sub_ne_zero.mpr hp))]


end SecondTransition
end
