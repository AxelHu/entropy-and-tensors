import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.FieldSimp

/-!
Fourier transform of a hyperbolic pair, cardinality of the phase-space
code, and extension of correction characters across the ambient inclusion.
-/

noncomputable section
namespace CatalyticCodes
open Finset
open scoped Classical

variable {H A : Type*} [AddCommGroup H] [AddCommGroup A]
variable (f : H →+ A)

def phaseCode (B : H →+ AddChar H ℂ) : AddSubgroup (H × AddChar A ℂ) where
  carrier := {z | B z.1 = z.2.compAddMonoidHom f}
  zero_mem' := by simp; ext; simp
  add_mem' := by
    intro u v hu hv
    change B u.1 = _ at hu
    change B v.1 = _ at hv
    change B (u.1+v.1) = (u.2+v.2).compAddMonoidHom f
    rw [map_add,hu,hv]
    ext; simp
  neg_mem' := by
    intro u hu
    change B u.1 = _ at hu
    change B (-u.1) = (-u.2).compAddMonoidHom f
    rw [map_neg,hu]
    ext; simp

variable [Fintype H] [Fintype A]

omit [Fintype A] in
theorem fourier (B : H →+ AddChar H ℂ) (x : H) (y : AddChar A ℂ) :
    ∑ z : H, B x z * y (-(f z)) =
    if (x,y) ∈ phaseCode f B then (Fintype.card H : ℂ) else 0 := by
  have h := (B x - y.compAddMonoidHom f).sum_eq_ite
  simpa [AddChar.sub_apply,sub_eq_zero,phaseCode] using h

theorem extension_count (hf : Function.Injective f) (χ : AddChar H ℂ) :
    ∑ ψ : AddChar A ℂ, (if χ = ψ.compAddMonoidHom f then (Fintype.card H : ℂ) else 0) =
      (Fintype.card A : ℂ) := by
  have h (ψ : AddChar A ℂ) : ∑ z : H, χ z * ψ (-(f z)) =
      if χ = ψ.compAddMonoidHom f then (Fintype.card H : ℂ) else 0 := by
    simpa [AddChar.sub_apply,sub_eq_zero] using (χ - ψ.compAddMonoidHom f).sum_eq_ite
  simp_rw [← h]
  rw [sum_comm]
  simp_rw [← mul_sum,AddChar.sum_apply_eq_ite,neg_eq_zero,show ∀ z, f z = 0 ↔ z = 0 from
    fun z => ⟨fun e => hf (by simpa using e), fun e => by simp [e]⟩]
  simp

theorem extends_char (hf : Function.Injective f) (χ : AddChar H ℂ) :
    ∃ ψ : AddChar A ℂ, χ = ψ.compAddMonoidHom f := by
  by_contra! h
  have t := extension_count f hf χ
  simp [h] at t
  exact (Nat.cast_ne_zero (R := ℂ).mpr Fintype.card_ne_zero) t.symm

theorem code_card (hf : Function.Injective f) (B : H →+ AddChar H ℂ) :
    Fintype.card ↥(phaseCode f B) = Fintype.card A := by
  have h : ((Fintype.card ↥(phaseCode f B) : ℂ) * Fintype.card H) =
      (Fintype.card A : ℂ) * Fintype.card H := by
    calc
      _ = ∑ z : H × AddChar A ℂ,
        if z ∈ phaseCode f B then (Fintype.card H : ℂ) else 0 := by
          rw [← sum_filter,sum_const,nsmul_eq_mul, Fintype.card_subtype]
      _ = ∑ x : H, ∑ ψ : AddChar A ℂ,
        if B x = ψ.compAddMonoidHom f then (Fintype.card H : ℂ) else 0 := by
          rw [Fintype.sum_prod_type]; rfl
      _ = _ := by simp [extension_count f hf,mul_comm]
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ (by simp) h)

end CatalyticCodes
