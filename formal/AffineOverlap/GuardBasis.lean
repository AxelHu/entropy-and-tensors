import AffineOverlap.Orbit
import Mathlib.Analysis.Normed.Algebra.Basic

/-! The guard estimate with actual words, not formal linear combinations. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical

variable {R E : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def readCost {ι : Type*} [Fintype ι] (g : ι → R) (F : R →ₗ[ℝ] E) :=
  ∑ i, ‖F (g i)‖^2

omit [FiniteDimensional ℝ R] in
lemma readCost_view (H : Submonoid R) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (hull H)) (F : R →ₗ[ℝ] E) :
    orbit (R := hull H) (E := E) b (F.comp (hull H).val.toLinearMap) =
    readCost (fun i => (b i).val) F := rfl

omit [FiniteDimensional ℝ R] in
lemma next_view (H : Submonoid R) (F : R →ₗ[ℝ] E) (p : hull H) :
    nextForm (R := hull H) (E := E) (F.comp (hull H).val.toLinearMap) p =
    (nextForm F p.val).comp (hull H).val.toLinearMap := by
  ext
  rfl

theorem guard_basis (H : Submonoid R) :
    ∃ B : Set (hull H), ∃ _ : Fintype B, ∃ g : B → R, ∃ C : ℝ,
      0 ≤ C ∧ (∀ i, g i ∈ H) ∧
      (∀ (F : R →ₗ[ℝ] E), readCost g F = 0 → F 1 = 0) ∧
      ∀ (F : R →ₗ[ℝ] E) (P Q : R), P ∈ H → Q * P = 1 → P * Q = 1 →
        readCost g (nextForm F P) ≤ C * ‖P‖^2 * readCost g F ∧
        readCost g F ≤ C * ‖Q‖^2 * readCost g (nextForm F P) := by
  obtain ⟨B,hB,hf,b,he⟩ := actual_basis H
  letI : Fintype B := Fintype.ofFinite B
  refine ⟨B,inferInstance,fun i => (b i).val,orbitCost (R := hull H) b,
    orbitCost_nn (R := hull H) b,?_,?_,?_⟩
  · intro i
    change (b i).val ∈ H
    rw [he]
    exact hB i.2
  · intro F h
    have ht := point_le (R := hull H) (E := E) b
      (F.comp (hull H).val.toLinearMap) 1
    rw [readCost_view, h, mul_zero] at ht
    change ‖F 1‖^2 ≤ 0 at ht
    exact norm_eq_zero.mp (by nlinarith)
  · intro F P Q hp hq hpq
    have h : P ∈ hull H := Algebra.subset_adjoin hp
    let p : hull H := ⟨P,h⟩
    let q : hull H := ⟨Q,left_inverse_mem _ h hq⟩
    have hh : p*q = 1 := Subtype.ext hpq
    have hu := orbit_upper (R := hull H) (E := E) b (F.comp (hull H).val.toLinearMap) p
    have hl := orbit_lower (R := hull H) (E := E) b (F.comp (hull H).val.toLinearMap) hh
    rw [next_view,readCost_view,readCost_view] at hu hl
    exact ⟨hu,hl⟩

end AffineOverlap
