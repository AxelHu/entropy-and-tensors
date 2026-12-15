import ExteriorSieve.Tilting
import ExteriorSieve.Tails

noncomputable section
namespace ExteriorSieve
open Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {s t : Finset ι} {f : Finset ι → ℝ}
  {i : ι} {a b : ℝ} {G F : Finset ι → Prop}

variable {w : ι → ι → ℝ} {T : ℕ} {ε : ℝ}

def allowance (T : ℕ) (μ ε b : ℝ) := 2 *
  (2 * (ε * Real.exp (6*μ) + (6*μ)^T / T.factorial) +
    μ * Real.exp (3*μ) * (Real.exp (3*b) - 1))

lemma premium_bound (ha : 0 ≤ a) (hw : ∀ i j, 1 ≤ w i j)
    (bound : ∀ i, a * (∑ j, (w i j - 1)) ≤ b) :
    (∑ e, premium a w e) ≤ a * Fintype.card ι * Real.exp (3*a*Fintype.card ι) *
      (Real.exp (3*b) - 1) := by
  rw [premium_total]
  have z (i : ι) (_ : i ∈ univ) :=
    mul_le_mul_of_nonneg_left (premium_local ha (hw i) (bound i)) ha
  apply le_trans (sum_le_sum z)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A finite comparison with joint Bernoulli probabilities.
The one-site cost b charges only the excess over independence.
The other input ε concerns uniform choices of sites, not joint hits. -/
theorem stopped_tv {p q : Finset ι → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (ha : 0 ≤ a) (he : 0 ≤ ε)
    (her : ∀ {u v}, u ⊆ v → G v → G u) (h0 : G ∅)
    (size : ∀ t, G t → t.card < T)
    (bad : ∀ j < T, ((failures G j).card : ℝ) ≤
      ε * ((Fintype.card ι : ℝ)^j / j.factorial))
    (hw : ∀ i j, 1 ≤ w i j)
    (bound : ∀ i, a * (∑ j, (w i j - 1)) ≤ b)
    (ind : ∀ t, G t → hit p t = a^t.card)
    (law : ∀ e, boundary G e → hit p (enlarged e) =
      a^(enlarged e).card * ∏ i ∈ e.1, w e.2 i)
    (iid : ∀ t, hit q t = a^t.card) (hf : ∀ t, |f t| ≤ 1) :
    |avg p f - avg q f| ≤ allowance T (a*Fintype.card ι) ε b := by
  have unweighted : flux G q = baseFlux G a := by simp only [flux,baseFlux,iid]
  have free := exit_budget ha he size bad
  have tilted := add_le_add (le_trans (tilt ha hw law)
    (add_le_add free (premium_bound ha hw bound))) (le_trans unweighted.le free)
  refine le_trans (sieve hp hq her h0 (fun t ht => (ind t ht).trans (iid t).symm) hf) ?_
  refine mul_le_mul_of_nonneg_left (le_trans tilted ?_) (by norm_num)
  simp only [mul_assoc]
  exact le_of_eq (by ring)

end ExteriorSieve
end
