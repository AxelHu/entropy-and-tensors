import PlaneDiameter.ConicGrid
import PlaneDiameter.ConicFees
import PlaneDiameter.Tables

/-! The lower reference test in Finch's shape conjecture, certified in the
kernel. Only the 292 upper comparisons from the manuscript remain external. -/
noncomputable section
open Set Complex Finset
namespace PlaneDiameter
open Conic

private theorem conic_reference : LowerTest core ∧
    (66752761179583535866896473835822138404:ℝ) / 10^38 ≤ price reuleaux := by
  let w (i : Fin 216) : ℤ := (wt i : ℤ)
  let D (i j : Fin 216) : ℤ := (lower (node i) (node j) : ℤ)
  let y (i : Fin 216) := toC (node i)
  have hs : (∑ i : Fin 216, wt i) = 1000000000000 := by
    simpa only [← sumN_eq] using weight_sum
  have hf : (∑ i : Fin 216, wt i *
      ∑ j : Fin 216, wt j * lower (node i) (node j)) =
        66752761179583535866896473835822138404 := by
    simpa only [oneRow, sumN_eq] using fee_exact
  have hz : fee D w = 66752761179583535866896473835822138404 := by
    unfold fee gross D w
    exact_mod_cast hf
  have sumw : ∑ i, w i = Q := by unfold Q w; exact_mod_cast hs
  have nonnegw (i : Fin 216) : 0 ≤ w i := Int.natCast_nonneg _
  constructor
  · refine ⟨Fin 216, inferInstance, w, D, y, node_core, sumw, nonnegw, ?_, ?_⟩
    · intro i j
      obtain ⟨l,u⟩ := lower_spec (node i) (node j) (node_den i) (node_den j)
      simp only [dm,y,mat,D,T,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
      rw [abs_le]
      constructor <;> linarith
    · rw [hz]
      norm_num [budget,T,Q,error]
  · have law : Law (digit w) := by
      refine ⟨fun i => div_nonneg ?_ (by norm_num [Q]),total_digits sumw⟩
      exact_mod_cast nonnegw i
    have bound := ref_price (atomic_limit reference) (digit w) law y node_core
    calc
      _ = pair (digit w) (mat D) := by rw [eval_pair,hz]; norm_num [T,Q]
      _ ≤ pair (digit w) (dm y) := by
        unfold pair
        exact sum_le_sum (fun i _ => sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (by simpa only [mat,D,T,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,dm,y]
                using (lower_spec (node i) (node j) (node_den i) (node_den j)).1)
            (mul_nonneg (law.pos i) (law.pos j)))
      _ ≤ _ := bound

theorem lower_test_certified : LowerTest core := conic_reference.1

theorem conic_price_lower :
    (66752761179583535866896473835822138404:ℝ) / 10^38 ≤ price reuleaux :=
  conic_reference.2

/-- The former explicit lower-table hypothesis is now discharged, not
replaced with an equivalent numerical assumption. -/
theorem tables_iff_upper :
    Tables ↔ ∀ (n : ℕ), 1 ≤ n → n ≤ 28 → ∀ (k : Param), Mesh (tiles n) k →
      ∃ G : Set ℂ, Panels G (n/500) k (stamp n) ∧ UpperTest G (budget - stamp n/500) :=
  ⟨fun h => h.2, fun h => ⟨lower_test_certified,h⟩⟩

end PlaneDiameter
