import ExteriorSieve.Density
import ExteriorSieve.Estimate

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {j n T : ℕ} {H : ι → Submodule K (Fin n → K)}

variable {r c u L g : ℕ} [Fintype K] [Fintype ι] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
lemma mass_small (F : ι ≃ Grass K n r)
    (s : Resonance n r (finrank K W) h c g) :
    (price K W r (h+3))⁻¹ * Fintype.card ι ≤ 2*(Nat.card K : ℝ) := by
  have z := grass_density (K := K) s.ambient
  rw [←Nat.card_congr F, Nat.card_eq_fintype_card (α := ι)] at z
  have p : 0 < (Nat.card K : ℝ) := by exact_mod_cast Nat.card_pos
  have e := s.resonant
  rw [mul_comm] at e
  rw [price,e,←div_eq_inv_mul,div_le_iff₀ (by positivity),mul_assoc,mul_comm (Nat.card K : ℝ),
    ←pow_succ]
  exact_mod_cast z

lemma exp_gap {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    Real.exp (3*x) - 1 ≤ (3*x) * Real.exp 3 := by
  have e := Real.add_one_le_exp (-(3*x))
  have u := mul_le_mul_of_nonneg_left e (Real.exp_pos (3*x)).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at u
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : 3*x ≤ 3))
    (show 0 ≤ 3*x by positivity)]

def majorant (q r h T L g : ℕ) : ℝ :=
  (4*census h L*Real.exp (12*q) + 12*q*r*Real.exp (6*q)*Real.exp 3) / (q:ℝ)^g +
    4*((12*q:ℝ)^T / T.factorial)

lemma allowance_bound {q : ℕ} {μ : ℝ} (hq : 2 ≤ q)
    (h₀ : 0 ≤ μ) (hm : μ ≤ 2*q) (hr : r ≤ g) :
    allowance T μ ((census h L : ℝ)/(q:ℝ)^g) (r/(q:ℝ)^g) ≤
      majorant q r h T L g := by
  have p : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have small : (r:ℝ)/(q:ℝ)^g ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hr.trans ((Nat.lt_two_pow_self (n := g)).le.trans
      (Nat.pow_le_pow_left hq g))
  have le : 6*μ ≤ 12*q := by linarith
  have le' : 3*μ ≤ 6*q := by linarith
  have t₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le)
    (by positivity : 0 ≤ (census h L : ℝ)/(q:ℝ)^g)
  have t₂ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) le T)
    (by positivity : 0 ≤ (T.factorial:ℝ))
  have t₃ := mul_le_mul (mul_le_mul hm (Real.exp_le_exp.mpr le')
      (by positivity) (by positivity))
    (exp_gap (by positivity) small)
    (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  unfold allowance majorant
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add t₁ t₂) (by norm_num : (0:ℝ) ≤ 2)) t₃)
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

/-- Explicit finite estimate for the whole random point configuration.
Use k = h+3, q = |K| and m = dim W; T, u, L and g are integer parameters.
The mean size is bounded by 2q. -/
theorem resonant_bound (F : ι ≃ Grass K n r)
    (s : Resonance n r (finrank K W) h c g)
    (hw : Window (Nat.card K) n r h T u L g) (hr : r ≤ g)
    (f : Finset ι → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    |avg (nullLaw W (fun i => (F i).val) (h+3)) f -
      avg (iid ι (price K W r (h+3))⁻¹) f| ≤ majorant (Nat.card K) r h T L g := by
  have hin : Injective (fun i => (F i).val) := fun _ _ e => F.injective (Subtype.ext e)
  have ge : 1 ≤ price K W r (h+3) := price_ge
  exact (grassmannian_tv F hw rfl (toll_cost hin (fun i => (F i).property) s)
    f hf).trans (allowance_bound (by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card)
      (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans ge)) (by positivity)) (mass_small F s) hr)

end ExteriorSieve
end
