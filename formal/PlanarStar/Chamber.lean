import PlanarStar.Nonsingular
import PlanarStar.Larger
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! A chamber is one of the orders of the half angles.
The observer is the first label; the last three carry the probability. -/
open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 1000000

def ray (u : ℝ) : Vec 2 := ![cos u,sin u]
def half (a b c : ℝ) : Vec 4 := ![a,0,c,π/2+b]
def angles (a b c : ℝ) : Vec 4 := fun i => 2*half a b c i
def denom (b c : ℝ) := 2*sin c*cos b*cos (c-b)
def masses (b c : ℝ) : Vec 3 := fun i =>
  ![sin (c-b)*cos (c-b),sin b*cos b,sin c*cos c] i / denom b c

def scene (a b c : ℝ) : Scene :=
  let θ := angles a b c
  ⟨fun i => ray (θ i),fun i j => G (θ i) (θ j), masses b c,
   fun i => chord (θ 0) (θ i.succ)⟩

structure Inside (a b c : ℝ) : Prop where
  a0 : 0 < a
  ab : a < b
  bc : b < c
  cp : c < π/2

namespace Inside
variable {a b c : ℝ} (h : Inside a b c)
include h

lemma den : 0 < denom b c := by
  rcases h with ⟨ha,hb,hc,hp⟩
  have h₁ := sin_pos_of_pos_of_lt_pi (by linarith : 0 < c) (by linarith)
  have h₂ := cos_pos_of_mem_Ioo (show b ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith,by linarith⟩)
  have h₃ := cos_pos_of_mem_Ioo (show c-b ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith,by linarith⟩)
  unfold denom; positivity

lemma order (i j : Fin 4) (ne : i ≠ j)
    (hp : i.val=1 ∨ j.val ≠ 1 ∧ i.val < j.val) :
    half a b c i < half a b c j ∧ half a b c j < half a b c i+π := by
  rcases h with ⟨ha,hb,hc,hp'⟩
  revert ne hp
  fin_cases i <;> fin_cases j <;> norm_num [half] <;> constructor <;> linarith

lemma light (i j : Fin 4) (ne : i ≠ j) :
    0 < chord (angles a b c i) (angles a b c j) := by
  have hstep (i j : Fin 4) (ne : i ≠ j) (hp : i.val=1 ∨ j.val ≠ 1 ∧ i.val < j.val) :
      0 < chord (angles a b c i) (angles a b c j) := by
    obtain ⟨h₁,h₂⟩ := h.order i j ne hp
    rw [chord_comm,chord,angles,angles,
      show (2*half a b c j - 2*half a b c i)/2 = half a b c j - half a b c i by ring]
    have hr := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₁) (by linarith)
    positivity
  by_cases hp : i.val=1 ∨ j.val ≠ 1 ∧ i.val < j.val
  · exact hstep i j ne hp
  rw [chord_comm]
  exact hstep j i (Ne.symm ne) (by omega)

lemma edges (i : Fin 3) : 0 < (scene a b c).l i := h.light 0 i.succ (Fin.succ_ne_zero i).symm

lemma tan_chain :
    0 < tan (a/2) ∧ tan (a/2) < tan (b/2) ∧ tan (b/2) < tan (c/2) ∧ tan (c/2) < 1 := by
  rcases h with ⟨ha,hb,hc,hp⟩
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith),
    tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith),
    tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith),?_⟩
  rw [← tan_pi_div_four]
  exact tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)

end Inside
end PlanarStar
