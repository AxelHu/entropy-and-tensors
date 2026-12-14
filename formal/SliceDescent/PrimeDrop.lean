import SliceDescent.Roots
import SliceDescent.Bound

/-! Failure of a linear descent bound over *every* positive-characteristic
ground field of infinite imperfection degree, in every order at least
three. The numerical bound holds simultaneously for all tilts. -/
namespace SliceDescent.Prime
open Finset
noncomputable section
variable {p r d : ℕ}

variable {K : Type*} [Field K] [Fact p.Prime] [CharP K p]
  (L : Type*) [Field L] [Algebra K L] [CharP L p] [IsAlgClosed L]

theorem exponential (h : ¬FiniteDimensional (Pows K p) K) (hd : 2 ≤ d) (r : ℕ) :
    ∃ T : (Fin d → Digits p r) → K, sr K (form T) = p^r ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 →
        (sr L (extend L T):ℝ) ≤ d * (numerator p d x / x^(p-1)) ^ r := by
  obtain ⟨t,s,ht,hs⟩ := free_roots h L r
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine ⟨tensor t,ground ht hs,?_⟩
  intro x h0 h1
  have b := drop (d:=n+1) (carry ht)
  apply le_trans (b := ((n+2 : ℕ):ℝ) * (low p r (n+2)).card)
  · exact_mod_cast b
  · exact mul_le_mul_of_nonneg_left (low_bound _ h0 h1) (Nat.cast_nonneg _)

theorem unbounded (h : ¬FiniteDimensional (Pows K p) K) (hd : 2 < d) (R : ℕ) :
    ∃ (r : ℕ) (T : (Fin d → Digits p r) → K),
      R * sr L (extend L T) < sr K (form T) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨x,hx,x1,xt⟩ := tilt hp hd
  let q := numerator p d x / x^(p-1)
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / ((R:ℝ)*d+1) by positivity)
    (show q / p < 1 by rw [div_lt_one hp']; exact xt)
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hr
  obtain ⟨T,hT,he⟩ := exponential L h hd.le r
  refine ⟨r,T,?_⟩
  rw [hT]
  have hn : 0 ≤ q := by unfold q numerator; positivity
  have e : (R:ℝ) * (sr L (extend L T):ℝ) < (p:ℝ)^r := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (he x hx x1.le) (Nat.cast_nonneg R))
    change (R:ℝ) * (d * q^r) < _
    rw [← mul_assoc,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg hn r)) hr
  exact_mod_cast e

end
end SliceDescent.Prime

#print axioms SliceDescent.Prime.unbounded
