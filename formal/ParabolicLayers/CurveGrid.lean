import ParabolicLayers.Gap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-! The elementary vertical-fibre bound behind the algebraic-curve assertion of #86.
The variables are ordered as ℝ[x][y]. Distinct abscissae and ordinates are all
that matter: the ordinate grid may even vary between columns. -/

noncomputable section
namespace ParabolicLayers
open Finset Polynomial
open scoped Classical

abbrev PlanePoly := Polynomial (Polynomial ℝ)

def curveEval (P : PlanePoly) (p : Plane) : ℝ := (P.map (evalRingHom p.1)).eval p.2

lemma root_count {I : Type*} [Fintype I] (v : I → ℝ) (hv : Function.Injective v)
    (Q : Polynomial ℝ) (hQ : Q ≠ 0) :
    (univ.filter (fun i => Q.eval (v i) = 0)).card ≤ Q.natDegree := by
  classical
  let S := univ.filter (fun i => Q.eval (v i) = 0)
  have hsub : (S.image v).val ⊆ Q.roots := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show z ∈ S.image v from hz)
    exact (mem_roots hQ).mpr (mem_filter.mp hi).2
  exact (Finset.card_image_of_injective _ hv) ▸ (card_le_degree_of_subset_roots hsub)

lemma curveEval_cont (P : PlanePoly) : Continuous (curveEval P) := by
  induction P using Polynomial.induction_on' with
  | add Q R hQ hR =>
    change Continuous (fun p : Plane => ((Q+R).map (evalRingHom p.1)).eval p.2)
    simpa only [Polynomial.map_add, Polynomial.eval_add] using hQ.add hR
  | monomial n c =>
    change Continuous (fun p : Plane => ((monomial n c).map (evalRingHom p.1)).eval p.2)
    simpa only [Polynomial.map_monomial, Polynomial.eval_monomial] using
      (c.continuous.comp continuous_fst).mul (continuous_snd.pow n)

lemma curveGrid_count {I K : Type*} [Fintype I] [Fintype K]
    (x : I → ℝ) (y : I → K → ℝ) (hx : Function.Injective x)
    (hy : ∀ i, Function.Injective (y i)) (P : PlanePoly) (hP : P ≠ 0) :
    (∑ i, (univ.filter (fun k => curveEval P (x i, y i k) = 0)).card) ≤
      Fintype.card I * P.natDegree + P.leadingCoeff.natDegree * Fintype.card K := by
  classical
  let bad := fun i => P.leadingCoeff.eval (x i) = 0
  have bound (i : I) :
      (univ.filter (fun k => curveEval P (x i, y i k) = 0)).card ≤
        P.natDegree + (if bad i then Fintype.card K else 0) := by
    by_cases h : bad i
    · calc
        _ ≤ Fintype.card K := Finset.card_le_univ _
        _ ≤ _ := by simp [h]
    · have hn : P.map (evalRingHom (x i)) ≠ 0 := by
        intro he
        apply h
        have hh := congrArg (fun Q : Polynomial ℝ => Q.coeff P.natDegree) he
        change (P.coeff P.natDegree).eval (x i) = 0
        simpa only [coeff_map,coeff_zero] using hh
      simpa [h,curveEval] using
        (root_count _ (hy i) _ hn).trans (Polynomial.natDegree_map_le (f := evalRingHom (x i)))
  calc
    _ ≤ _ := sum_le_sum (fun i _ => bound i)
    _ = Fintype.card I * P.natDegree + (univ.filter bad).card * Fintype.card K := by
      rw [sum_add_distrib]
      simp [Finset.sum_ite, Nat.mul_comm]
    _ ≤ _ := by
      gcongr
      exact root_count _ hx _ (Polynomial.leadingCoeff_ne_zero.mpr hP)

end ParabolicLayers
