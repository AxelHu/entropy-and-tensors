import SliceDescent.PolynomialBox
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Quantitative bound on the number of low-degree monomials. We take
the tilt as x^d so that the comparison uses only integral exponents. -/
namespace SliceDescent.Prime
open Finset
noncomputable section
variable {p r d : ℕ}

open Filter Topology

def numerator (p d : ℕ) (x : ℝ) := ∑ a ∈ range p, x ^ (d*a)

theorem low_bound (r : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ((low p r d).card : ℝ) ≤ (numerator p d x / x^(p-1)) ^ r := by
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul,mul_comm (p-1)]
  have eq : (numerator p d x)^r =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r => range p), x^(d*∑ i, f i) := by
    have e := prod_univ_sum (fun _ : Fin r => range p) (fun _ a => x^(d*a))
    simpa only [prod_const,card_univ,Fintype.card_fin,numerator,prod_pow_eq_pow_sum,
      ← mul_sum] using e
  rw [eq,← nsmul_eq_mul,← sum_const]
  apply le_trans (b := ∑ f ∈ low p r d, x^(d*∑ i, f i))
  · exact sum_le_sum (fun a ha => pow_le_pow_of_le_one h0.le h1 (mem_filter.mp ha).2)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

lemma tilt (hp : 1 < p) (hd : 2 < d) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ numerator p d x / x^(p-1) < p := by
  let f := fun x : ℝ => numerator p d x - p * x^(p-1)
  have der : HasDerivAt (numerator p d) (∑ a ∈ range p, (d*a : ℝ)) 1 := by
    have h (a : ℕ) (_ : a ∈ range p) :
        HasDerivAt (fun x : ℝ => x^(d*a)) (d*a : ℝ) 1 := by
      simpa using (hasDerivAt_pow (d*a) (1:ℝ))
    simpa [numerator,Finset.sum_fn] using HasDerivAt.sum h
  have hf : deriv f 1 > 0 := by
    change deriv (numerator p d - fun y : ℝ => (p:ℝ)*y^(p-1)) 1 > 0
    rw [(der.sub ((hasDerivAt_pow (p-1) (1:ℝ)).const_mul (p : ℝ))).deriv]
    rw [one_pow,mul_one,← mul_sum]
    have e : (∑ a ∈ range p, (a:ℝ))*2 = (p:ℝ)*↑(p-1) := by
      simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n:ℝ)) (sum_range_id_mul_two p)
    have hd' : (2:ℝ) < d := by exact_mod_cast hd
    have hp' : (0:ℝ) < ↑(p-1) := by exact_mod_cast show 0 < p-1 by omega
    nlinarith [show 0 < (p:ℝ)*↑(p-1) by positivity]
  have f1 : f 1 = 0 := by simp [f,numerator]
  have he : ∀ᶠ x in 𝓝[<] (1:ℝ), SignType.sign (f x) = SignType.sign (x-1) :=
    nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hf f1)
  have hpos : ∀ᶠ x in 𝓝[<] (1:ℝ), 0 < x := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  obtain ⟨x,hx,k,u⟩ := (he.and (hpos.and self_mem_nhdsWithin)).exists
  have u' : x < 1 := u
  rw [sign_neg (sub_neg.mpr u'),sign_eq_neg_one_iff] at hx
  exact ⟨x,k,u',(div_lt_iff₀ (by positivity)).mpr (sub_neg.mp hx)⟩

end
end SliceDescent.Prime
