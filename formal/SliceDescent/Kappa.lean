import SliceDescent.Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The cap-set constant, with its stated real exponent. -/
namespace SliceDescent.Prime
open Finset
noncomputable section
variable {p r d : ℕ}

def ratio (p d : ℕ) (x : ℝ) :=
  (∑ a ∈ range p, x^a) / x^(((p-1:ℕ):ℝ) / d)

def kappa (p d : ℕ) := sInf (ratio p d '' Set.Ioc 0 1)

lemma change_variable (hd : d ≠ 0) {x : ℝ} (hx : 0 < x) :
    ratio p d (x^d) = numerator p d x / x^(p-1) := by
  unfold ratio numerator
  simp_rw [pow_mul]
  rw [← Real.rpow_natCast_mul hx.le]
  rw [mul_div_cancel₀ _ (by exact_mod_cast hd : (d:ℝ) ≠ 0),Real.rpow_natCast]

lemma optimum (hp : 1 < p) (hd : 2 < d) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ kappa p d = numerator p d x / x^(p-1) ∧
      kappa p d < p := by
  let f (x : ℝ) := numerator p d x / x^(p-1)
  have p1 : (1:ℝ) < p := by exact_mod_cast hp
  have hi : (p:ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ p1).le
  have hc : ContinuousOn f (Set.Icc (p:ℝ)⁻¹ 1) := by
    have h : Continuous (numerator p d) := continuous_finset_sum _
      (fun a _ => continuous_id.pow _)
    refine h.continuousOn.div (continuous_id.pow _).continuousOn ?_
    intro x hx
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (p:ℝ)⁻¹) hx.1))
  obtain ⟨y,hy,he⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hi) hc
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity : 0 < (p:ℝ)⁻¹) hy.1
  have hl {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : f y ≤ f x := by
    by_cases hb : (p:ℝ)⁻¹ ≤ x
    · exact he ⟨hb,hx1⟩
    apply le_trans (he (show (1:ℝ) ∈ Set.Icc _ _ from ⟨hi,le_rfl⟩))
    have f1 : f 1 = (p:ℝ) := by simp [f,numerator]
    rw [f1,le_div_iff₀ (by positivity)]
    have hv : x^(p-1) ≤ x := by
      simpa using pow_le_pow_of_le_one hx.le hx1 (show 1 ≤ p-1 by omega)
    apply le_trans (mul_le_mul_of_nonneg_left (hv.trans (not_le.mp hb).le) (zero_le_one.trans p1.le))
    rw [mul_inv_cancel₀ (by positivity : (p:ℝ) ≠ 0)]
    simpa using single_le_sum (s:=range p) (f:=fun a => x^(d*a))
      (by intros; positivity) (mem_range.mpr (show 0 < p by omega))
  have hd' : d ≠ 0 := by omega
  have hopt : kappa p d = f y := by
    apply IsLeast.csInf_eq
    refine ⟨⟨y^d,⟨by positivity,pow_le_one₀ hy0.le hy.2⟩,change_variable hd' hy0⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hx0 : 0 < x := hx.1
    have h' : 0 < x ^ (d:ℝ)⁻¹ := Real.rpow_pos_of_pos hx0 _
    have h1 := Real.rpow_le_one hx0.le hx.2 (by positivity : 0 ≤ (d:ℝ)⁻¹)
    have eq := change_variable (p:=p) hd' h'
    rw [Real.rpow_inv_natCast_pow hx0.le hd'] at eq
    rw [eq]
    exact hl h' h1
  refine ⟨y,hy0,hy.2,hopt,?_⟩
  rw [hopt]
  obtain ⟨x,hx,h1,h⟩ := tilt hp hd
  exact (hl hx h1.le).trans_lt h

end
end SliceDescent.Prime
