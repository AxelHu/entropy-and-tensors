import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The scalar equation puts the private points on the same sphere as the anchors. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

structure Scale (n : ℕ) where
  c : ℝ
  a : ℝ
  cp : 0 < c
  ap : 0 < a
  unit : (n+1:ℝ)*c = 1
  eq : n*(a+c)^2+(a/2)^2 = 1-2*c+n*c^2

variable {n : ℕ}

def Scale.rho (s : Scale n) : ℝ := 1-2*s.c+n*s.c^2

lemma Scale.shrink (s : Scale n) : 0 < 1-n*s.c := by
  linarith [s.cp,s.unit]

lemma Scale.pos (s : Scale n) : 0 < s.rho := by
  unfold rho
  rw [← s.eq]
  have h := s.ap
  positivity

lemma scale_exists (hn : 2 ≤ n) : Nonempty (Scale n) := by
  let c : ℝ := 1 / (n+1:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hj : (n+1:ℝ)*c=1 := by unfold c; field_simp
  let f (x : ℝ) := (n:ℝ)*(x+c)^2+(x/2)^2
  have hf : ContinuousOn f (Set.Icc 0 1) := by unfold f; fun_prop
  have nh : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : f 0 < 1-2*c+n*c^2 := by
    unfold f
    nlinarith [mul_le_mul_of_nonneg_right nh hc.le]
  have h1 : 1-2*c+n*c^2 ≤ f 1 := by
    unfold f
    nlinarith [mul_le_mul_of_nonneg_right nh hc.le]
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc zero_le_one hf ⟨h0.le,h1⟩
  have hp : 0 < a := lt_of_le_of_ne ha.1 (by intro e; subst a; linarith)
  exact ⟨⟨c,a,hc,hp,hj,h⟩⟩

end ExtremeBalls
