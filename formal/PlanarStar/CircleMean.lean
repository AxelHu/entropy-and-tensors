import PlanarStar.TransferPlane
import Mathlib.MeasureTheory.Integral.Prod

/-! The angular and the normalized spherical definitions give the same constant. -/
open Real Finset Metric Module MeasureTheory Filter
noncomputable section
namespace PlanarStar
open StarRatio (Shell uniform norm_shell)
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma integral_chord (a : ℝ) :
    (∫ t in (0:ℝ)..2*π, chord a t) = 2*π*C := by
  have h := shift_modes 0 a 1 0 0
  simp only [residual,zero_mul,sub_zero,add_zero,mul_one] at h
  have hc : Continuous (chord a) := by unfold chord;fun_prop
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  linarith

lemma chord_plane (hd : finrank ℝ E = 2) : StarRatio.chord E = C := by
  let F := identify hd
  let p (t : ℝ) : Shell E := ⟨F.symm (arrow t),by
    rw [mem_sphere,dist_zero_right,F.symm.norm_map,norm_arrow]⟩
  let k (t : ℝ) (u : Shell E) := ‖(p t:E) - (u:E)‖
  let I := Set.Ioc (0:ℝ) (2*π)
  have hp : Continuous (fun t => (p t:E)) := by
    apply F.symm.continuous.comp
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i;fin_cases i <;> simp [ray] <;> fun_prop
  have hh : Continuous (Function.uncurry k) :=
    ((hp.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).norm
  have hi : Integrable (Function.uncurry k) ((volume.restrict I).prod (uniform E)) := by
    refine Integrable.of_bound hh.aestronglyMeasurable 2 (Eventually.of_forall ?_)
    rintro ⟨t,u⟩
    change ‖‖(p t:E)-(u:E)‖‖ ≤ _
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by rw [norm_shell,norm_shell];norm_num)
  have hk (u : Shell E) : (∫ t in I,k t u) = 2*π*C := by
    obtain ⟨a,ha⟩ := angle_rep (F u)
    rw [F.norm_map,norm_shell,one_smul] at ha
    have he : (fun t => k t u) = chord a := by
      ext t
      unfold k
      rw [← F.norm_map,map_sub,← ha,show F (p t)=arrow t from F.apply_symm_apply _,
        dist_arrow,chord_comm]
    rw [he]
    exact (intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)).symm.trans
      (integral_chord a)
  have hu (t) : (∫ u, k t u ∂uniform E) = StarRatio.chord E :=
    StarRatio.chord_average E (p t)
  have hm := integral_integral_swap hi
  simp only [hk,hu] at hm
  rw [show I=Set.Ioc (0:ℝ) (2*π) by rfl,←intervalIntegral.integral_of_le
    (by positivity : (0:ℝ)≤2*π),intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,integral_const,probReal_univ,one_smul] at hm
  exact mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) hm

end PlanarStar
