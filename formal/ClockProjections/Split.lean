import ClockProjections.Gap

/-! A single cut works for all rows whose pullbacks, and all transported defects, are small. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

variable {P δ : ℝ}

lemma cut_test {B : Frame ι} {x D v : Row ι} {S : Finset ι}
    (hp : 1 ≤ P) (hc : (Fintype.card ι : ℝ) ≤ P)
    (hS : Spaced S D P) (hv : Small v P) (hx : Small x P)
    (he : Small (error B x) (1/P^7)) (hr : Small (pull B v) (1/P^7))
    (hw : ∀ i, Small (defect B D i) (1/P^7)) :
    ‖evalR v (mask S x)‖ ≤ 3 / P := by
  have hp' : 0 < P := lt_of_lt_of_le zero_lt_one hp
  have hτ : 0 ≤ 1 / P^7 := by positivity
  have h₁ := hS.control hτ hw
  have h₂ : Small (fit (cross B S) x) (P*(P^2*(1/P^7)*P)) :=
    fun i => eval_bound (h₁ i) hx (by positivity) hp'.le hc
  rw [masking B]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add
    (eval_bound hv (mask_small he hτ S) hp'.le hτ hc)
    (eval_bound hr (mask_small hx hp'.le S) hτ hp'.le hc)))
    (eval_bound hv h₂ hp'.le (by positivity) hc)).trans
  have hsmall : P*(P*(1/P^7)) ≤ 1/P := by
    calc
      _ = 1/P^5 := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le hp' (le_self_pow₀ hp (by decide : 5 ≠ 0))
  have heq : P*(1/P^7*P) = P*(P*(1/P^7)) := by ring
  have hlarge : P*(P*(P*(P^2*(1/P^7)*P))) = 1/P := by field_simp
  rw [heq,hlarge,show (3:ℝ)/P = 1/P + 1/P + 1/P by ring]
  exact add_le_add (add_le_add hsmall hsmall) le_rfl

def Split (a b : ι) (U : Finset (Row ι)) (δ η : ℝ) (x : Row ι) : Prop :=
  ∃ S : Finset ι, Separates S a b ∧
    ∀ u ∈ U, ‖evalR u x‖ ≤ δ → ‖evalR u (mask S x)‖ ≤ η

def Predicts (B : Frame ι) (x : Row ι) (P δ : ℝ) : Prop :=
  Small (error B x) (P * δ)

lemma Predicts.tight {B : Frame ι} {x : Row ι}
    (h : Predicts B x P δ) (hp : 0 < P) (hd : P^8 * δ ≤ 1) :
    Small (error B x) (1/P^7) := by
  apply Small.mono h
  rw [le_div_iff₀ (by positivity : 0 < P^7)]
  convert hd using 1
  ring

end ClockProjections
