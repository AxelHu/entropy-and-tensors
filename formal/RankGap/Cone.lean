import RankGap.Witness
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FunProp

/-! # Separation from the closed cone of mixtures over arbitrary division rings -/
namespace RankGap
noncomputable section

open Point

set_option maxHeartbeats 1500000

theorem gap_add (x y : Profile) : gap (x+y) = gap x + gap y := by
  simp only [gap, Pi.add_apply]
  ring

theorem gap_smul (c : ℝ) (x : Profile) : gap (c • x) = c * gap x := by
  simp only [gap, Pi.smul_apply, smul_eq_mul]
  ring

theorem gap_continuous : Continuous gap := by
  unfold gap
  fun_prop

/-- One may mix different dimensions and characteristics, even allowing
arbitrary division rings. -/
inductive Mix : Profile → Prop where
  | zero : Mix 0
  | field {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (X : Point → Submodule K V) : Mix (profile X)
  | add {x y : Profile} : Mix x → Mix y → Mix (x+y)
  | smul {x : Profile} (c : ℝ) : 0 ≤ c → Mix x → Mix (c • x)

theorem mixed_nonneg {x : Profile} (hx : Mix x) : 0 ≤ gap x := by
  induction hx with
  | zero => simp [gap]
  | field X => exact field_nonneg X
  | add _ _ ha hb => rw [gap_add]; exact add_nonneg ha hb
  | smul c hc _ ha => rw [gap_smul]; exact mul_nonneg hc ha

universe u v

def mixedCone : Set Profile := closure {x | Mix.{u,v} x}

theorem closed_nonneg {x : Profile} (hx : x ∈ mixedCone.{u,v}) : 0 ≤ gap x := by
  have h : {y | Mix.{u,v} y} ⊆ {y | 0 ≤ gap y} := fun _ hy => mixed_nonneg hy
  exact closure_minimal h (isClosed_le continuous_const gap_continuous) hx

/-- The explicit `ZMod 4` profile lies outside even the closed cone. -/
theorem separation : h4 ∉ mixedCone.{u,v} := by
  intro hx
  have h := closed_nonneg hx
  rw [witness_gap] at h
  norm_num at h

end
end RankGap
