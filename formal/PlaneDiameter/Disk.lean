import PlaneDiameter.Orbit

/-! The exact disk estimate by averaging the dual bound against rotations. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

open intervalIntegral

def cross (p : ι → ℝ) (x : ι → ℂ) (t : ℝ) :=
  ∑ i, ∑ j, p i*p j * dist (x i) (turn t * x j)

lemma rotate_bound {p : ι → ℝ} (hp : Law p) (x : ι → ℂ) (t : ℝ) :
    pair p (dm x) ≤ cross p x t := by
  let y (i) := turn t * x i
  have h : dm y = dm x := by
    funext i j
    unfold dm y
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,norm_turn,one_mul]
  have h' := dual hp hp.sum x y
  rw [h] at h'
  have he : avg p (fun i => field p y (x i)) = cross p x t := by
    simp only [avg,field,cross,y,mul_sum,← mul_assoc]
  rw [he] at h'
  linarith

lemma cross_cont (p : ι → ℝ) (x : ι → ℂ) : Continuous (cross p x) := by
  unfold cross turn
  fun_prop

lemma circle_limit (r : ℝ) : Limit (Metric.sphere (0:ℂ) r) (4*r/π) := by
  intro J _ p hp x hx
  have hn (i) : ‖x i‖ = r := by simpa [Metric.mem_sphere] using hx i
  have h :
      (∫ _t in (0:ℝ)..(2*π), pair p (dm x)) ≤ ∫ t in (0:ℝ)..(2*π), cross p x t :=
    integral_mono_on (by positivity) intervalIntegral.intervalIntegrable_const
      ((cross_cont p x).intervalIntegrable _ _) (fun t _ => rotate_bound hp x t)
  have he : (∫ t in (0:ℝ)..(2*π), cross p x t) = r*8 := by
    have ht (i j) : Continuous (fun t => p i*p j * dist (x i) (turn t * x j)) := by
      unfold turn; fun_prop
    unfold cross
    rw [integral_finset_sum]
    · calc
        _ = ∑ i, ∑ j, p i * p j * (r*8) := by
          apply sum_congr rfl
          intro i _
          rw [integral_finset_sum (fun j _ => (ht i j).intervalIntegrable _ _)]
          apply sum_congr rfl
          intro j _
          rw [integral_const_mul,orbit_integral ((hn i).trans (hn j).symm),hn]
        _ = _ := by simp_rw [← sum_mul]; rw [hp.sum_pairs,one_mul]
    · intro i _
      have hh : Continuous (fun t => ∑ j, p i*p j * dist (x i) (turn t * x j)) := by
        unfold turn; fun_prop
      exact hh.intervalIntegrable _ _
  rw [integral_const,he,smul_eq_mul] at h
  rw [le_div_iff₀ Real.pi_pos]
  linarith

theorem disk_limit {r : ℝ} (hr : 0 ≤ r) : Limit (Metric.closedBall (0:ℂ) r) (4*r/π) := by
  rw [← convexHull_sphere_eq_closedBall _ hr]
  exact hull (circle_limit r)
