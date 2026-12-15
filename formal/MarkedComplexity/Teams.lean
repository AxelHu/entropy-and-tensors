import MarkedComplexity.Lift
import MarkedComplexity.Counterexample
import MarkedComplexity.Triple

namespace MarkedComplexity
open Finset
open scoped BigOperators

variable {n : ℕ}

noncomputable def team (s : V) (P : J → Prop) [DecidablePred P]
    (g : J → Word n → ℂ) (x : Data n) : ℂ :=
  ∏ j, if P j ∧ read (row j) s = 0 then g j (project (row j) x) else 1

lemma team_fixed (s : V) (P : J → Prop) [DecidablePred P]
    (g : J → Word n → ℂ) : Fixed (shift s) (team s P g) := by
  intro x h
  refine prod_congr rfl fun j _ ↦ ?_
  split
  · next e => rw [project_shift, e.2, zero_smul, add_zero]
  · rfl

lemma team_small (s : V) (P : J → Prop) [DecidablePred P]
    {g : J → Word n → ℂ} (hg : ∀ j, Bounded (g j)) : Small (team s P g) := by
  intro x
  unfold team
  rw [norm_prod]
  refine prod_le_one (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  split
  · exact hg _ _
  · simp

noncomputable def U₃ (f : Word n → ℂ) : ℝ :=
  ‖𝔼 h, 𝔼 i, 𝔼 j, 𝔼 t, diff j (diff i (diff h f)) t‖ ^ ((8 : ℝ)⁻¹)

theorem control (f : Word n → ℂ) {g : J → Word n → ℂ} (hg : ∀ j, Bounded (g j)) :
    ‖Λ f g‖ ≤ U₃ f := by
  let P : J → Prop := fun _ ↦ True
  let Q : J → Prop := fun j ↦ read (row j) u ≠ 0
  let R : J → Prop := fun j ↦ read (row j) u ≠ 0 ∧ read (row j) v ≠ 0
  classical
  have hx (x : Data n) : f (project mark x) * (∏ j, g j (project (row j) x)) =
      team u P g x * (team v Q g x * (team w R g x * f (project mark x))) := by
    rw [← mul_assoc, ← mul_assoc, mul_comm (f _)]
    congr 1
    unfold team
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    by_cases hu : read (row j) u = 0
    · simp [P,Q,R,hu]
    by_cases hv : read (row j) v = 0
    · simp [P,Q,R,hu,hv]
    have hw := ((cover j).resolve_left hu).resolve_left hv
    simp [P,Q,R,hu,hv,hw]
  have h := triple _ _ _ (team_small u P hg) (team_fixed u P g)
    (team_small v Q hg) (team_fixed v Q g)
    (team_small w R hg) (team_fixed w R g) (fun x ↦ f (project mark x))
  simp_rw [diff_mark live.1, diff_mark live.2.1, diff_mark live.2.2, mark_average] at h
  unfold Λ U₃
  simp_rw [hx]
  have hc := Real.rpow_le_rpow (by positivity) h (show 0 ≤ (↑(8 : ℕ) : ℝ)⁻¹ by positivity)
  rw [← Real.rpow_natCast_mul (norm_nonneg _), mul_inv_cancel₀ (by norm_num), Real.rpow_one] at hc
  simpa using hc

end MarkedComplexity
