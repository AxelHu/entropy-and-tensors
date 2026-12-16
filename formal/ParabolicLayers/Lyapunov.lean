import ParabolicLayers.System

/-! Common eigenvectors and the numerical value of the capped Lyapunov dimension. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

theorem vertical_only (p : Plane)
    (h : ∀ d, ∃ a : ℝ, lin d p = a • p) : p.1 = 0 := by
  by_contra hp
  obtain ⟨a,ha⟩ := h (false,false,false)
  obtain ⟨b,hb⟩ := h (true,false,false)
  have ht := congrArg Prod.fst ha
  have hu := congrArg Prod.fst hb
  dsimp [lin] at ht hu
  have he : a = b := mul_right_cancel₀ hp (ht.symm.trans hu)
  subst b
  have hh := congrArg Prod.snd (ha.trans hb.symm)
  norm_num [lin,u,bit] at hh
  exact hp (by linarith)

def H : ℝ := -∑ _ : Digit, (1/8:ℝ)*Real.log (1/8)

lemma H_eq : H = Real.log 2 + Real.log 4 := by
  rw [H,sum_const,card_univ,nsmul_eq_mul,one_div (8:ℝ),Real.log_inv]
  norm_num [Fintype.card_prod]
  rw [show (8:ℝ) = 2*4 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  ring

def prediction (h x y : ℝ) :=
  min 2 (if h ≤ x then h/x else 1 + (h-x)/y)

theorem predicted :
    0 < Real.log 2 ∧ Real.log 2 < Real.log 4 ∧
    H = Real.log 2 + Real.log 4 ∧
    prediction H (Real.log 2) (Real.log 4) = 2 := by
  have hx := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hy := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 4)
  refine ⟨hx,hy,H_eq,?_⟩
  rw [prediction,H_eq,if_neg (by linarith),add_sub_cancel_left,div_self (hx.trans hy).ne']
  norm_num

end ParabolicLayers
