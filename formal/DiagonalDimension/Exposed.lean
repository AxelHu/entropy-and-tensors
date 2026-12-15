import DiagonalDimension.Aperture
import DiagonalDimension.PrefixFee

/-! The residual entropy after revealing a perturbed prefix's mesh, not its exact location. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

variable {Γ : Type*} [Fintype Γ] (ν : Law Γ) (Z : Γ → I → ℝ)

def exposed (n : ℕ) (s p : I → ℝ) := CE (indep (D.law n) ν)
  (fun z => D.tailKey s (p + Z z.2) z.1)
  (fun z => D.fine S (p + Z z.2) z.1)

lemma noise_tariff (p : I → ℝ) (hz : ∀ i, axisV ν Z i ≤ 2) :
    ν.H (fun y => tag (p + Z y)) ≤ (Fintype.card I:ℝ) * penalty 2 := by
  let f y := tag (p + Z y)
  have ht : ν.H f = CE ν (fun _ => ()) f := by
    rw [CE,H_const,sub_zero]
    exact ν.H_congr (by intro x y; simp [finer])
  refine ht.le.trans ((CE_family ν _ _).trans ?_)
  have hu (i : I) : ν.H (fun y => f y i) ≤ penalty 2 := by
    have h : spread ν (fun y => (p+Z y) i) ≤ 2*(1:ℕ)^2 := by
      simpa [axisV,spread] using hz i
    simpa [f,tag] using price_spread ν _ (by decide : 0 < 1) h
  exact (sum_le_sum (s:=univ) fun i _ => (CE_le ν (fun _ => ()) _).trans (hu i)).trans_eq
    (by simp)

lemma exposed_lower (n : ℕ) (s p : I → ℝ) (hz : ∀ i, axisV ν Z i ≤ 2) :
    D.N S ν Z n ≤ D.exposed S ν Z n s p +
      (Fintype.card I:ℝ) * penalty 2 + fee I (2*1+1) := by
  let μ := indep (D.law n) ν
  let a (z : W A n × Γ) := D.L z.1
  let b (z : W A n × Γ) := tag (p+Z z.2)
  let g (z : W A n × Γ) := D.fine S (p+Z z.2) z.1
  let k (z : W A n × Γ) := D.tailKey s (p+Z z.2) z.1
  have hu : CE μ a k ≤ (Fintype.card I:ℝ) * penalty 2 := by
    refine le_trans (CE_mono μ a k b ?_) ((CE_le μ a b).trans ?_)
    · intro x y he hf
      exact Prod.ext (Prod.ext rfl he) hf
    · exact ((maps_snd _ _).entropy (fun y => tag (p + Z y))).trans_le (noise_tariff ν Z p hz)
  have he := (CE_lower μ g k a).trans (add_le_add_right hu _)
  refine le_trans (CE_upper' μ _ a g ?_) (add_le_add_left he _)
  refine close_fee μ (finer a g) (fun z => (D.X S z.1 + Z z.2) / D.L z.1) (n:=1) ?_
  intro x y _ _ h' i
  have ht := same_cell (x:=((D.X S y.1 + (p+Z y.2)) / D.L y.1) i)
    (y:=((D.X S x.1 + (p+Z x.2)) / D.L x.1) i) (congrFun (Prod.mk.inj h').2 i)
  have ea : D.L y.1 = D.L x.1 := (Prod.mk.inj h').1
  simp only [ea,Pi.div_apply,Pi.add_apply,Nat.cast_one] at *
  exact (le_of_eq (congrArg abs (by ring))).trans ht

end DIFS

end DiagonalDimension
