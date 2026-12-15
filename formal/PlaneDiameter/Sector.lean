import PlaneDiameter.Contact

/-! On the enclosing circle, being strictly inside a contact disk excludes a sector. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma miss {b s u : ℝ} (hb : phase b) (h : dist (radial s b) (-radial u b) < 1) :
    2*b < |s-u| := by
  have hr : 0 < radius b := by linarith [(radius_range hb).1]
  have hh : radial s b- -radial u b = (radius b:ℂ)*turn u*(turn (s-u)+1) := by
    unfold radial
    rw [Complex.real_smul,Complex.real_smul,mul_add,mul_one,mul_assoc,← turn_add,
      add_sub_cancel,sub_neg_eq_add]
  rw [dist_eq_norm,hh,norm_mul,norm_mul,norm_turn,mul_one,norm_real,Real.norm_of_nonneg hr.le] at h
  have ht : ‖turn (s-u)+1‖ < 2*Real.cos b := by
    refine lt_of_mul_lt_mul_left ?_ hr.le
    linarith [radius_id hb]
  by_contra! he
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show 2*b ≤ π by linarith [hb.2, Real.pi_pos]) he
  rw [Real.cos_abs,Real.cos_two_mul] at hc
  have hq := pow_lt_pow_left₀ ht (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Complex.sq_norm,Complex.normSq_add,← Complex.sq_norm, norm_turn] at hq
  simp only [map_one,mul_one,turn_re] at hq
  linarith

def succeed (k : Param) (θ : ℝ) (j : Fin 3) :=
  center j+2*π/3+slope k (j+1)*θ

lemma choose_sector (k : Param) (θ : ℝ) (x : ℂ) :
    ∃ (s : ℝ) (j : Fin 3), turn x.arg=turn s ∧ angle k θ j ≤ s ∧ s ≤ succeed k θ j := by
  let a := angle k θ
  obtain ⟨s,⟨hs,hs'⟩,ht⟩ := turn_period.exists_mem_Ico (by positivity) x.arg (a 0)
  have h0 : succeed k θ 0 = a 1 := by unfold succeed a angle center; norm_num
  have h1 : succeed k θ 1 = a 2 := by unfold succeed a angle center; norm_num [show (1:Fin 3)+1=2 by decide]; ring
  have h2 : succeed k θ 2 = a 0 + 2*π := by
    unfold succeed a angle center
    rw [show (2:Fin 3)+1=0 by decide]
    norm_num
    ring
  rcases le_total s (a 1) with h|h
  · exact ⟨s,0,ht,hs,h.trans_eq h0.symm⟩
  rcases le_total s (a 2) with q|q
  · exact ⟨s,1,ht,h,q.trans_eq h1.symm⟩
  · exact ⟨s,2,ht,q,hs'.le.trans_eq h2.symm⟩

lemma succeed_dir (k : Param) (θ : ℝ) (j : Fin 3) :
    turn (succeed k θ j) = turn (angle k θ (j+1)) := by
  suffices h : succeed k θ j = angle k θ (j+1) ∨ succeed k θ j = angle k θ (j+1)+2*π by
    rcases h with h|h
    · rw [h]
    · rw [h,turn_period _]
  unfold succeed angle center
  fin_cases j
  · left
    norm_num
  · left
    norm_num [show (1:Fin 3)+1=2 by decide]
    ring
  · right
    norm_num
    ring
