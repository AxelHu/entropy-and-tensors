import ParabolicLayers.Dimension
import ParabolicLayers.Singular
import ParabolicLayers.Lyapunov
import ParabolicLayers.Quadratic
import ParabolicLayers.Field

/-! One simultaneous witness to all the elementary and metric assertions. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

open DiagonalDimension

def disk (x : Plane) (r : ℝ) := {y : Plane | length₂ (y-x) < r}

lemma disk_bounds (x : Plane) (r : ℝ) (_ : 0 < r) :
    ball x ((1/2)*r) ⊆ disk x r ∧ disk x r ⊆ ball x (1*r) := by
  constructor
  · intro y hy
    apply (length₂_upper (y-x)).trans_lt
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hy
    dsimp
    linarith
  intro y hy
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,one_mul]
  exact ⟨(length₂_first (y-x)).trans_lt hy,(length₂_second (y-x)).trans_lt hy⟩

theorem euclidean_local :
    ∀ᵐ p ∂μ, Tendsto (fun r => Real.log (μ.real (disk p r)) / Real.log r) (𝓝[>] 0) (𝓝 (3/2)) := by
  filter_upwards [plane_local,Measure.support_mem_ae (μ:=μ)] with p hp hs
  exact compare_balls hs hp (by norm_num) (by norm_num) _ (disk_bounds p)

theorem witness :
    (∀ d, Function.Bijective (branch d)) ∧
    (∀ d p q, ((branch d p).1 - (branch d q).1)^2 + ((branch d p).2 - (branch d q).2)^2
      ≤ (1/2 : ℝ) * ((p.1-q.1)^2+(p.2-q.2)^2)) ∧
    (∃ d e p, lin d (lin e p) ≠ lin e (lin d p)) ∧
    (∀ p : Plane, (∀ d, ∃ a : ℝ, lin d p = a • p) → p.1 = 0) ∧
    (∀ n (w w' : Word n), w ≠ w' → ∀ p, (1/60:ℝ)^n ≤ dist (act w p) (act w' p)) ∧
    (∀ w : ℕ → List Digit, (∀ n, (w n).length = n) →
      Tendsto (fun n : ℕ => Real.log (sSup (singularSet (w n))) / n) atTop (𝓝 (-Real.log 2)) ∧
      Tendsto (fun n : ℕ => Real.log (sInf (singularSet (w n))) / n) atTop (𝓝 (-Real.log 4)) ∧
      ∀ n, (w n).foldr lin (0,1) = (0,1/4^n)) ∧
    (0 < Real.log 2 ∧ Real.log 2 < Real.log 4 ∧
      H = Real.log 2 + Real.log 4 ∧ prediction H (Real.log 2) (Real.log 4) = 2) ∧
    ∃ ν : Measure Plane, IsProbabilityMeasure ν ∧
      ν = Measure.sum (fun d => ENNReal.ofReal (1/8) • ν.map (branch d)) ∧
      (∀ A B C D E F, (∀ᵐ p ∂ν, polynomial A B C D E F p = 0) →
        A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0) ∧
      exactDim (ν.map Prod.fst) 1 ∧ exactDim ν (3/2) ∧
      (∀ᵐ p ∂ν, Tendsto (fun r => Real.log (ν.real (disk p r)) / Real.log r)
        (𝓝[>] 0) (𝓝 (3/2))) ∧
      min (1:ℝ) (3/2) = 1 ∧ 3/2 < prediction H (Real.log 2) (Real.log 4) :=
  ⟨branch_bijective,branch_contracts,noncommuting,vertical_only,
    fun _ _ _ => exponential_separation,exponents,predicted,μ,prob,fixed,no_quad,
    projection_dimension,plane_dimension,euclidean_local,by norm_num,
    by rw [predicted.2.2.2]; norm_num⟩

end ParabolicLayers
