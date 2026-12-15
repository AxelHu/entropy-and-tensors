import PlaneDiameter.Radial
import PlaneDiameter.Average

/-! Boundary labels. The closing endpoint is evaluated at angle 2π, not 0. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

abbrev Param := Fin 3 → ℝ
def Triangle (k : Param) : Prop := Law k
def beta (θ : ℝ) := (π-θ)/6
def center (j : Fin 3) := 2*π*(j.val:ℝ)/3
def slope (k : Param) (j : Fin 3) := (k j - k (j-1))/3
def innerSlope (k : Param) (j : Fin 3) (t : ℝ) := slope k j - t/6
def outer (k : Param) (j : Fin 3) (t : ℝ) := (1-t)*(slope k j-1/3)+t*(slope k (j+1)+1/3)
def xArc (k : Param) (j : Fin 3) (t θ : ℝ) :=
  turn (center j + t*π/6+innerSlope k j t*θ) - radial (center j + slope k j*θ) (beta θ)
def yArc (k : Param) (j : Fin 3) (t θ : ℝ) :=
  radial (center j + π/3+outer k j t*θ) (beta θ)
def trace (k : Param) (θ : ℝ) : Set ℂ :=
  {z | ∃ (j : Fin 3) (t : ℝ),
        (|t| ≤ 1 ∧ z=xArc k j t θ) ∨ (t ∈ Icc (0:ℝ) 1 ∧ z=yArc k j t θ)}

lemma beta_ok {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) π) : phase (beta θ) := by
  unfold beta
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma unit {k : Param} (hk : Triangle k) (j : Fin 3) : k j ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨hk.pos j,?_⟩
  exact (single_le_sum (f:=k) (fun i _ => hk.pos i) (mem_univ j)).trans_eq hk.sum

lemma slope_small {k : Param} (hk : Triangle k) (j : Fin 3) : |slope k j| ≤ 1/3 := by
  obtain ⟨h,h'⟩ := unit hk j
  obtain ⟨g,g'⟩ := unit hk (j-1)
  unfold slope
  rw [abs_le]
  constructor <;> linarith

lemma inner_small {k : Param} (hk : Triangle k) (j : Fin 3) {t : ℝ}
    (ht : |t| ≤ 1) : |innerSlope k j t| ≤ 1/2 := by
  have h := abs_le.mp (slope_small hk j)
  unfold innerSlope
  rw [abs_le] at ht ⊢
  constructor <;> linarith

lemma outer_small {k : Param} (hk : Triangle k) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : |outer k j t| ≤ 2/3 := by
  have h := abs_le.mp (slope_small hk j)
  have g := abs_le.mp (slope_small hk (j+1))
  have hp := sub_nonneg.mpr ht.2
  unfold outer
  rw [abs_le]
  constructor
  · nlinarith [ht.1,ht.2,mul_le_mul_of_nonneg_left h.1 hp, mul_le_mul_of_nonneg_left g.1 ht.1]
  · nlinarith [ht.1,ht.2,mul_le_mul_of_nonneg_left h.2 hp, mul_le_mul_of_nonneg_left g.2 ht.1]
