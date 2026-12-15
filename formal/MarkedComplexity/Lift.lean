import MarkedComplexity.Design
import MarkedComplexity.CS

namespace MarkedComplexity
open Finset
open scoped BigOperators

variable {n : ℕ}

def shift (v : V) : Word n →+ Data n where
  toFun t i j := v j * t i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

theorem project_shift (x : Data n) (r v : V) (t : Word n) :
    project r (x + shift v t) = project r x + read r v • t := by
  ext i
  simp [project, read, shift, Pi.smul_apply]
  ring

lemma project_mark (x : Data n) {s : V} (hs : read mark s = 1) (t : Word n) :
    project mark (x + shift s t) = project mark x + t := by
  rw [project_shift, hs, one_smul]

lemma diff_mark {s : V} (hs : read mark s = 1) (t : Word n) (f : Word n → ℂ) :
    diff (shift s t) (fun x ↦ f (project mark x)) = fun x ↦ diff t f (project mark x) := by
  funext x; simp only [diff, project_mark _ hs]

lemma mark_average (f : Word n → ℂ) :
    (𝔼 x : Data n, f (project mark x)) = 𝔼 t, f t := by
  have he (t : Word n) : (𝔼 x : Data n, f (project mark x)) =
      𝔼 x : Data n, f (project mark x + t) := by
    symm
    exact Fintype.expect_equiv (Equiv.addRight (shift u t)) _ _ fun x ↦ by
      change f (project mark x + t) = f (project mark (x + shift u t))
      rw [project_mark _ live.1]
  conv_lhs => rw [← Fintype.expect_const (ι := Word n) (𝔼 x : Data n, f (project mark x))]
  conv_lhs => arg 2; ext t; rw [he t]
  rw [expect_comm]
  conv_rhs => rw [← Fintype.expect_const (ι := Data n) (𝔼 t, f t)]
  exact expect_congr rfl fun x _ ↦ Fintype.expect_equiv (Equiv.addLeft (project mark x)) _ _
    fun _ ↦ rfl

end MarkedComplexity
