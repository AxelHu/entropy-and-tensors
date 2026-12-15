import DiagonalDimension.ScalePressure
import DiagonalDimension.Frame
import DiagonalDimension.Transfer

/-! Combining the inverse-word budget with the coordinate deficit test. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable (B : Finset (List A))

def depth := B.sup List.length

def tariff := ∑ w : B, ((D.law w.1.length).p w.1.get)⁻¹

def copy {Γ : Type*} (Z : Γ → I → ℝ) (w : B) : Γ → I → ℝ := atScale (D.rat w.1) Z

def combine {Γ : Type*} (Z : Γ → I → ℝ) := tally (D.copy B Z) univ

lemma copy_val {Γ : Type*} (Z : Γ → I → ℝ) (w : B) (z : Γ) (i : I) :
    D.copy B Z w z i = D.invR w.1 i * Z z i := by
  simp [copy,atScale,invR,div_eq_mul_inv,mul_comm]

lemma tariff_nn : 0 ≤ D.tariff B := sum_nonneg fun _ _ => inv_nonneg.mpr ((D.law _).nn _)

lemma rat_get (w : List A) : D.L w.get = D.rat w := by simp [L]

variable [Fintype I] {Γ : Type*} [Fintype Γ] (S : Finset I) (ν : Law Γ) (Z : Γ → I → ℝ)

lemma transfer_all (n : ℕ) :
    ∑ w : B, (gain (D.law n) D.L (D.X S) ν (D.copy B Z w) + fee I 2) ≤
      D.tariff B * D.budget S ν Z (depth B) n := by
  rw [tariff,sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [le_inv_mul_iff₀ (words_pos D.μ D.pos w.1.get),copy,←rat_get]
  exact D.transfer S ν Z (le_sup (f:=List.length) w.2) w.1.get n

theorem frame_pressure (n : ℕ) (T : Finset I) (ht : T ⊆ S) :
    mean (D.law n) (fun x => deficit (iid B ν) (keep T) (atScale (D.L x) (D.combine B Z))) ≤
    D.F S n - D.F T n + fee I 2 + fee I (Fintype.card B+1) +
      D.tariff B * D.budget S ν Z (depth B) n := by
  have h := pressure_bound (D.law n) D.L (D.X S) T (fun _ : B => ν) (D.copy B Z) univ
  have he : trim T (D.X S (n:=n)) = D.X T := funext fun x => keep_twice ht (D.B x)
  rw [he,card_univ] at h
  exact h.trans (add_le_add_right (D.transfer_all B S ν Z n) _)

end DIFS

end DiagonalDimension
