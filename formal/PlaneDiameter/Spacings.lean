import PlaneDiameter.Tripod

/-! Normalize the three nonnegative angle deficits, including their simultaneous zero. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma shares {u v w θ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u+v+w = θ) : ∃ k, Triangle k ∧ k 0 * θ = u ∧ k 1 * θ = v := by
  by_cases hθ : θ=0
  · refine ⟨fun _ => 1/3,⟨fun _ => by norm_num, ?_⟩, by linarith, by linarith⟩
    rw [Fin.sum_univ_three]
    norm_num
  have ht : 0 < θ := by rcases lt_or_gt_of_ne hθ with h|h <;> linarith
  let k := fun i : Fin 3 => (if i=0 then u else if i=1 then v else w)/θ
  refine ⟨k,⟨fun i => ?_,?_⟩,?_,?_⟩
  · apply div_nonneg _ ht.le
    split_ifs <;> assumption
  · rw [Fin.sum_univ_three]
    norm_num [k, show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide]
    field_simp
    linarith
  · simp [k,hθ]
  · simp [k,hθ]

omit [Fintype ι] in
lemma spacings {x : ι → ℂ} {c : ℂ} {r b g l h : ℝ}
    (ht : Tripod x c r b g l h) :
    0 ≤ π-6*b ∧ ∃ k, Triangle k ∧
      angle k (π-6*b) 1 = angle k (π-6*b) 0 - l ∧
      angle k (π-6*b) 2 = angle k (π-6*b) 1 + h := by
  have uu : 0 ≤ π-2*b- -l := by linarith [ht.gap₀]
  have vv : 0 ≤ π-2*b-h := by linarith [ht.gap₁]
  have ww : 0 ≤ π-2*b-(2*π+l-h) := by linarith [ht.gap₂]
  obtain ⟨k,hk,hu,hv⟩ := shares uu vv ww (θ:=π-6*b) (by ring)
  have he := hk.sum
  rw [Fin.sum_univ_three] at he
  have hed := congrArg (fun s => s*(π-6*b)) he
  refine ⟨by linarith,k,hk,?_,?_⟩
  all_goals
    unfold angle center slope
    norm_num [show (0:Fin 3)-1=2 by decide,show (1:Fin 3)-1=0 by decide,
      show (2:Fin 3)-1=1 by decide]
    linarith
