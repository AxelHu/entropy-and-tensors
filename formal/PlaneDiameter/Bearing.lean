import PlaneDiameter.Guide

/-! Each label lies within the enclosing radius and rotates coherently. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma in_disk {b t : ℝ} (hb : phase b) (ht : |t| ≤ 1) :
    ‖turn (t*b)-(radius b:ℂ)‖ ≤ 29/50 := by
  have hcos : Real.cos b ≤ Real.cos (t*b) := by
    rw [← Real.cos_abs (t*b)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hb.2,Real.pi_pos]) ?_
    rw [abs_mul,abs_of_nonneg hb.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hb.1
  have hs : 0 ≤ radius b := by linarith [(radius_range hb).1]
  have hm : 2 * radius b * Real.cos b = 1 := by
    have hc : Real.cos b ≠ 0 := by linarith [cos_near hb]
    unfold radius
    field_simp
  have hh : ‖turn (t*b)-(radius b:ℂ)‖^2 ≤ (radius b)^2 := by
    rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
      norm_turn,norm_real,Real.norm_eq_abs,sq_abs]
    simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,turn_re]
    linarith [mul_le_mul_of_nonneg_left hcos hs]
  apply le_trans _ (radius_range hb).2
  nlinarith

lemma rotate_label {θ : ℝ} {k : Param} {z : ℂ}
    (hθ : θ ∈ Icc (0:ℝ) π) (hz : z ∈ trace k θ) {g : ι → Param} {w : ι → ℝ}
    {h : ℝ} (r : Local k g w h) :
    ∃ (v : ℂ) (f : Param → ℝ), ‖v‖ ≤ 29/50 ∧ Good k g w (θ*(2*h/3)) f ∧
      z=turn (f k)*v ∧ ∀ p, turn (f p)*v ∈ trace p θ := by
  have hb := beta_ok hθ
  obtain ⟨j,t,⟨ht,rfl⟩|⟨ht,rfl⟩⟩ := hz
  · let v := turn (center j) * (turn (t*beta θ)-(radius (beta θ):ℂ))
    have hx (p : Param) : xArc p j t θ = turn (slope p j*θ)*v := by
      have he : center j + t*π/6+innerSlope p j t*θ =
          slope p j*θ+center j+t*beta θ := by unfold innerSlope beta; ring
      unfold xArc radial v
      rw [he,turn_add,turn_add,turn_add,Complex.real_smul]
      ring
    refine ⟨v,_,?_,(r.dir j).scaled hθ.1,hx k,fun p => ⟨j,t,Or.inl ⟨ht,(hx p).symm⟩⟩⟩
    unfold v
    rw [norm_mul,norm_turn,one_mul]
    exact in_disk hb ht
  · let v := (radius (beta θ):ℂ)*turn (center j+π/3)
    have hx (p : Param) : yArc p j t θ = turn (outer p j t*θ)*v := by
      unfold yArc radial v
      rw [turn_add,Complex.real_smul]
      ring
    refine ⟨v,_,?_,(r.exit j ht).scaled hθ.1,hx k,fun p => ⟨j,t,Or.inr ⟨ht,(hx p).symm⟩⟩⟩
    unfold v
    rw [norm_mul,norm_turn,mul_one,norm_real,Real.norm_eq_abs]
    exact radius_abs hb
