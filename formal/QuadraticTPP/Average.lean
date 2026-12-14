import QuadraticTPP.Bound
import Mathlib.Tactic.Linarith

/-! Pairing central characters gives a third-moment obstruction. -/
noncomputable section
namespace QuadraticTPP.Layer
open Subgroup
variable {G : Type*} [Group G] [Finite G] (s : Layer G)

abbrev Dual := AddChar (Additive s.W) ℂ

def width (χ : s.Dual) : ℝ :=
  Real.sqrt ((s.twisted χ.toMonoidHom).index : ℝ)

lemma submul (χ ψ : s.Dual) : s.width (χ * ψ) ≤ s.width χ * s.width ψ := by
  have h : s.twisted χ.toMonoidHom ⊓ s.twisted ψ.toMonoidHom ≤
      s.twisted (χ * ψ).toMonoidHom := by
    intro x hx y
    change χ.toMonoidHom (s.c x y) * ψ.toMonoidHom (s.c x y) = 1
    exact (congrArg₂ (· * ·) (hx.1 y) (hx.2 y)).trans (one_mul _)
  unfold width
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr ((Subgroup.index_antitone h).trans
    Subgroup.index_inf_le))

variable [Fintype (Additive s.W)]

theorem average (χ : s.Dual) :
    (Nat.card s.W : ℝ) * Real.sqrt (s.width χ) ≤ ∑ ψ : s.Dual, s.width ψ := by
  let e : Equiv.Perm s.Dual := (Equiv.inv s.Dual).trans (Equiv.mulLeft χ)
  have bound (ψ : s.Dual) : 2 * Real.sqrt (s.width χ) ≤ s.width (e ψ) + s.width ψ := by
    have he : e ψ * ψ = χ := inv_mul_cancel_right χ ψ
    have h := s.submul (e ψ) ψ
    rw [he] at h
    have nh (φ : s.Dual) : 0 ≤ s.width φ := Real.sqrt_nonneg _
    have ht := Real.sq_sqrt (nh χ)
    nlinarith [sq_nonneg (s.width (e ψ) - s.width ψ),
      Real.sqrt_nonneg (s.width χ), nh (e ψ), nh ψ]
  have he : (∑ ψ, s.width (e ψ)) = ∑ ψ, s.width ψ := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun ψ _ => bound ψ)
  have hc : Fintype.card s.Dual = Nat.card s.W := AddChar.card_eq.trans
    (Nat.card_eq_fintype_card (α := Additive s.W)).symm
  rw [Finset.sum_add_distrib, he, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at hs
  linarith

end QuadraticTPP.Layer
