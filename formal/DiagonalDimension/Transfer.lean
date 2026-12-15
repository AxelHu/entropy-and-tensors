import DiagonalDimension.Extensions

/-! A common-scale gain budget for each fixed inverse-word copy of an independent perturbation. -/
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

variable {Γ : Type*} [Fintype Γ] (S : Finset I) (ν : Law Γ) (Z : Γ → I → ℝ)

lemma one_weight {Ω : Type*} [Fintype Ω] (ρ : Law Ω) (f : Ω → ℝ)
    (h : ∀ x, 0 ≤ f x) (x : Ω) : ρ.p x * f x ≤ mean ρ f :=
  single_le_sum (s:=univ) (f:=fun y => ρ.p y * f y)
    (fun y _ => mul_nonneg (ρ.nn y) (h y)) (mem_univ x)

def budget (k n : ℕ) := D.N S ν Z (n+k) - D.F S n +
  D.cost + fee I (2*1+1) + fee I 2

theorem transfer {k : ℕ} (hm : m ≤ k) (w : W A m) (n : ℕ) :
    (D.law m).p w *
      (gain (D.law n) D.L (D.X S) ν (atScale (D.L w) Z) + fee I 2) ≤
      D.budget S ν Z k n := by
  let g (x : W A m) := D.N S ν (atScale (D.L x) Z) n
  have h := one_weight (D.law m) (fun x => g x - D.F S n + fee I 2)
    (fun x => by
      have hx := D.N_floor S ν (atScale (D.L x) Z) n
      unfold g
      linarith) w
  rw [mean_add,mean_sub,mean_const,mean_const] at h
  have hr := D.N_right S ν Z (m+n) (k-m)
  rw [show m+n+(k-m) = n+k by omega] at hr
  have hl : mean (D.law m) g ≤ _ := D.N_left S ν Z m n
  refine h.trans ?_
  unfold budget
  linarith [D.F_nn S (k-m)]

end DIFS

end DiagonalDimension
