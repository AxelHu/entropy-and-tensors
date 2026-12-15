import ExteriorEntropy.SmallEnd
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

open Filter
variable {D Q A M B q z : ℕ}

/-- A single exponential reserve covers every polynomial ambient budget. -/
lemma eventual_reserve (B k : ℕ) :
    ∃ T : ℕ, ∀ Q ≥ T, B*Q^k ≤ 2^Q := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)
  have h2 := h1.const_mul (B:ℝ)
  rw [mul_zero] at h2
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨T,fun Q hQ => ?_⟩
  have h : B*((Q:ℝ)^k/(2:ℝ)^Q) < 1 := hT Q hQ
  rw [←mul_div_assoc,div_lt_one (by positivity : (0:ℝ) < 2^Q)] at h
  exact_mod_cast h.le

lemma poly_reserve (k M : ℕ) :
    ∃ T : ℕ, ∀ Q ≥ T, (k+6)*(M*Q)^(k+5) ≤ 2^Q := by
  obtain ⟨T,hT⟩ := eventual_reserve ((k+6)*M^(k+5)) (k+5)
  exact ⟨T,fun Q hQ => by rw [mul_pow,←mul_assoc];exact hT _ hQ⟩

lemma poly_holds (hr : 0 < r) (hA : r ≤ A)
    (hn : n ≤ A^2) (hz : z ≤ r.choose (k+2)*((k+2)*A^2)) :
    (1+z)*r+n+2 ≤ (k+6)*A^(k+5) := by
  have hp : 1 ≤ A := hr.trans_le hA
  have h1 := (Nat.choose_le_pow r (k+2)).trans (Nat.pow_le_pow_left hA (k+2))
  have h2 := Nat.mul_le_mul_right r (hz.trans (Nat.mul_le_mul_right _ h1))
  have h3 : z*r ≤ (k+2)*A^(k+5) := by
    refine h2.trans ((Nat.mul_le_mul_left _ hA).trans ?_)
    rw [show k+5 = k+2+3 by omega,pow_add]
    exact le_of_eq (by ring)
  have h4 := Nat.pow_le_pow_right hp (show 2 ≤ k+5 by omega)
  have h5 : r ≤ A^2 := hA.trans (by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2))
  have h6 := one_le_pow₀ hp (n := 2)
  rw [add_mul,one_mul]
  nlinarith only [h3,h4,h5,h6,hn]

end ExteriorEntropy
end
