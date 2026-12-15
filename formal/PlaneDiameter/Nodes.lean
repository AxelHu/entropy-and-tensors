import PlaneDiameter.Simplex
import PlaneDiameter.TableBound
import Mathlib.Analysis.Real.Pi.Bounds

/-! The square grid in the deformation angle. No approximation is made at its zero end. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def core := trace (fun _ => 0) 0
def stamp (n : ℕ) : ℝ := (n:ℝ)^2/500
def tiles (n : ℕ) := (n+1)/2
def gain : ℝ := 1/500-1/2000-1/1875

lemma zero_trace (k : Param) : trace k 0 = core := by
  ext z
  simp [core,trace,xArc,yArc]

lemma stamp_mono (n : ℕ) : stamp n < stamp (n+1) := by
  unfold stamp
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma stamp_range {n : ℕ} (hn : n ≤ 28) : stamp n ∈ Icc (0:ℝ) π := by
  unfold stamp
  have hc : (n:ℝ) ≤ 28 := by exact_mod_cast hn
  have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hc 2
  exact ⟨by positivity,by linarith [Real.pi_gt_three]⟩

def Tests : Prop :=
  LowerTest core ∧ ∀ (n : ℕ), 1 ≤ n → n ≤ 28 → ∀ (k : Param), Mesh (tiles n) k →
    ∃ G : Set ℂ, ArcMesh (trace k (stamp n)) G (n/500) ∧
      UpperTest G (budget - stamp n/500)

lemma subdivision {n : ℕ} {k : Param}
    (ht : Tests) (h1 : 1 ≤ n) (h2 : n ≤ 28) (hk : Mesh (tiles n) k) :
    Limit (trace k (stamp n)) (budget - stamp n/500 + stamp n/2000) := by
  obtain ⟨G, hg,hu⟩ := ht.2 n h1 h2 k hk
  intro J _ p hp x hx
  refine (blend_bound (mesh_blend hg) (UpperTest.bound hu) p hp x hx).trans_eq ?_
  unfold stamp
  ring

lemma angular_cost {n : ℕ} (h : 1 ≤ n) :
    2 * (stamp n ^ 2 / (30*(tiles n:ℝ)^2)) ≤ stamp n/1875 := by
  have hp : (0:ℝ) < tiles n := by
    exact_mod_cast (show 0 < tiles n by unfold tiles; omega)
  have hi : (n:ℝ) ≤ 2*(tiles n:ℝ) := by
    exact_mod_cast (show n ≤ 2*tiles n by unfold tiles; omega)
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg n) hi 2
  unfold stamp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (n:ℝ))]

theorem price_node {M : ℝ} {k : Param} {n : ℕ}
    (ht : Tests) (hc : Limit core M) (hk : Triangle k) (hn : n ≤ 28) :
    Limit (trace k (stamp n)) (M - gain*stamp n) := by
  intro J _ p hq x hx
  by_cases hz : n = 0
  · rw [hz, show stamp 0 = 0 by norm_num [stamp],zero_trace] at hx
    rw [hz, show stamp 0 = 0 by norm_num [stamp],mul_zero,sub_zero]
    exact hc p hq x hx
  have hp : 1 ≤ n := by omega
  obtain ⟨g,w,hg,hv⟩ := triangulate (m:=tiles n) (by unfold tiles; omega) hk
  have hl := angular_cover (stamp_range hn) hg
  let A := budget - stamp n/500 + stamp n/2000
  refine (common_bound (M:=fun _ => A) hg.law hl
    (fun j => subdivision ht hp hn (hv j)) p hq x hx).trans ?_
  rw [avg,← sum_mul,hg.law.sum,one_mul]
  unfold A gain
  linarith [angular_cost hp,LowerTest.bound ht.1 hc]
