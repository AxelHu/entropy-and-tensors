import DiagonalDimension.FrameUpper
import DiagonalDimension.Frequency

/-! The frame inequality in the Fourier coordinates. A collapsed axis costs no positive frequency. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

variable (B : Finset (List A)) {Γ : Type*} [Fintype Γ] (ν : Law Γ) (Z : Γ → I → ℝ)

def projects (q : I → ℕ) (s m : I → ℝ) (w : B) (x : Γ) :=
  test q m (D.copy B Z w x / s)

def Spans (c : ℝ) := ∀ x : I → ℝ, (∑ i, x i^2) ≤ c * D.energy B x

omit [Fintype Γ] in
lemma projects_sub (q : I → ℕ) (s m : I → ℝ) (w : B) (x y : Γ) :
    D.projects B Z q s m w x - D.projects B Z q s m w y = D.form w.1
      (fun i => m i / (Dsize I * q i * s i) * (Z x i - Z y i)) := by
  simp only [projects,test,←sum_sub_distrib,Pi.div_apply,copy_val,form]
  refine sum_congr rfl fun i _ => ?_
  rw [←div_div]
  ring

lemma test_energy (q : I → ℕ) (s m : I → ℝ) {c : ℝ} (hf : D.Spans B c) :
    ∑ i, (m i / (Dsize I * q i * s i))^2 * axisV ν Z i ≤
      c * ∑ w : B, spread ν (D.projects B Z q s m w) := by
  let g (p : Γ × Γ) (i : I) := m i / (Dsize I * q i * s i) * (Z p.1 i - Z p.2 i)
  have h := mean_mono (indep ν ν) (fun p => hf (g p))
  have he (p : Γ × Γ) : D.energy B (g p) =
      ∑ w : B, (D.projects B Z q s m w p.1 - D.projects B Z q s m w p.2)^2 := by
    unfold energy
    rw [←sum_attach]
    exact sum_congr rfl fun w _ => by rw [projects_sub]
  simp_rw [he] at h
  simp only [g,mul_pow,mean_sum,mean_left] at h
  exact h

end DIFS

end DiagonalDimension
