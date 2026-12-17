import PlaneDiameter.Solid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Certificate geometry: arc membership can be proved by rational quadratic
equalities, without any approximation of trigonometric values. -/
noncomputable section
open Set Complex
open scoped Real
namespace PlaneDiameter

lemma turn_imag (a : ℝ) : (turn a).im = Real.sin a := by
  have h := turn_Tre a
  simpa only [Complex.mul_I_re,neg_inj] using h

lemma core_of_unit_patch (j : Fin 3) (u : ℂ) (hu : ‖u‖ = 1)
    (hre : 0 ≤ u.re) (him : |u.im| ≤ 1/2) :
    turn (center j) * u + vertex j ∈ core := by
  have hi := abs_le.mp him
  have hI : u.im ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : Real.sin (Real.arcsin u.im) = u.im := Real.sin_arcsin' hI
  have eq : turn (Real.arcsin u.im) = u := by
    apply Complex.ext
    · rw [turn_re]
      have h := Real.sin_sq_add_cos_sq (Real.arcsin u.im)
      rw [hA] at h
      have k := Complex.sq_norm_sub_sq_re u
      rw [hu] at k
      apply (sq_eq_sq₀ (Real.cos_arcsin_nonneg _) hre).mp
      nlinarith
    · rw [turn_imag,hA]
  have ab : |Real.arcsin u.im| ≤ π/6 := by
    rw [abs_le]
    constructor
    · have hN : -u.im ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
      have k := (Real.arcsin_le_iff_le_sin hN (y:=π/6)
          ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).2
        (by rw [Real.sin_pi_div_six]; linarith)
      rw [Real.arcsin_neg] at k
      linarith
    · exact (Real.arcsin_le_iff_le_sin hI (y:=π/6)
          ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).2
        (by rw [Real.sin_pi_div_six]; linarith)
  let t := Real.arcsin u.im / (π/6)
  have hp : 0 < π/6 := by positivity
  have ht : |t| ≤ 1 := by
    rw [show |t| = |Real.arcsin u.im| / (π/6) by simp [t,abs_div,abs_of_pos hp]]
    exact (div_le_one hp).2 ab
  have hmul : t*π/6 = Real.arcsin u.im := by dsimp [t]; field_simp
  refine ⟨j,t,Or.inl ⟨ht,?_⟩⟩
  simp only [xArc,mul_zero,add_zero,hmul,turn_add,eq,vertex,radial,beta,
    neg_zero,radius_circ,spoke,Complex.real_smul,sub_eq_add_neg]

end PlaneDiameter
