import ExteriorSieve.Endpoint
import ExteriorSieve.Shell

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {j n T : ℕ} {H : ι → Submodule K (Fin n → K)}

variable [Fintype ι] [Finite K] {c g r d : ℕ}

lemma shell_price (inj : Injective H) (hr : ∀ i, cod (H i) = r)
    (s : Resonance n r (finrank K W) h c g)
    (hd : h+3 ≤ d) (dr : d < r) (i : ι) :
    (shell H i d).card * Nat.card K ^ (g + d.choose (h+3) * finrank K W) ≤
      Nat.card K ^ (r.choose (h+3) * finrank K W) := by
  have x := shell_bound inj hr i dr.le
  rw [finrank_pi,Fintype.card_fin] at x
  refine Nat.le_of_mul_le_mul_right ?_
    (pow_pos (Nat.card_pos (α := K)) ((r-d)*(r-d)+d*d))
  rw [←pow_add,mul_right_comm _ (Nat.card K ^ (g+_)) _]
  apply (Nat.mul_le_mul_right _ x).trans
  rw [←pow_add,add_comm]
  exact Nat.pow_le_pow_right Nat.card_pos (shell_cost_gap s hd dr)

lemma shell_cost_real (inj : Injective H) (hr : ∀ i, cod (H i) = r)
    (s : Resonance n r (finrank K W) h c g)
    (hd : h+3 ≤ d) (dr : d < r) (i : ι) :
    ((shell H i d).card : ℝ) * price K W d (h+3) ≤
      price K W r (h+3) / (Nat.card K : ℝ)^g := by
  have pos : (0:ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (price _ _ _ _)]
  unfold price
  rw [←pow_add]
  exact_mod_cast shell_price inj hr s hd dr i

lemma toll_cost (inj : Injective H) (hr : ∀ i, cod (H i) = r)
    (s : Resonance n r (finrank K W) h c g) (i : ι) :
    (price K W r (h+3))⁻¹ * (∑ j, (toll W H (h+3) i j - 1)) ≤
      r / (Nat.card K : ℝ)^g := by
  let p := price K W r (h+3)
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) price_ge
  let A := univ.erase i
  let D := fun j => cod (H j ⊔ H i)
  let f := fun j => toll W H (h+3) i j - 1
  have e : ∑ j, f j = ∑ j ∈ A, f j := by
    apply Eq.symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    have : j = i := by simpa [A] using hj
    simp [this,f,toll]
  have maps : ∀ j ∈ A, D j ∈ range r := fun j hj =>
    mem_range.mpr (far_lt inj hr (mem_erase.mp hj).1)
  have t (d : ℕ) (hd : d ∈ range r) :
      (∑ j ∈ A with D j = d, f j) ≤ p / (Nat.card K : ℝ)^g := by
    by_cases hi : h+3 ≤ d
    · apply le_trans _ (shell_cost_real inj hr s hi (mem_range.mp hd) i)
      rw [←nsmul_eq_mul,←sum_const]
      have sub : A.filter (fun j => D j = d) ⊆ shell H i d :=
        filter_subset_filter _ (subset_univ _)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => zero_le_one.trans price_ge))
      apply sum_le_sum
      intro j hj
      obtain ⟨z,b⟩ := mem_filter.mp hj
      rw [show f j = price K W (D j) (h+3) - 1 from
        congrArg (fun x : ℝ => x - 1) (if_neg (mem_erase.mp z).1 : toll W H (h+3) i j = _),b]
      exact sub_le_self _ zero_le_one
    apply le_trans _ (div_nonneg hp.le (by positivity))
    apply le_of_eq
    apply sum_eq_zero
    intro j hj
    obtain ⟨z,b⟩ := mem_filter.mp hj
    have l : cod (H j ⊔ H i) < h+3 := by change D j < _; omega
    simp [f,toll,(mem_erase.mp z).1,price,Nat.choose_eq_zero_of_lt l]
  change p⁻¹ * (∑ j, f j) ≤ _
  rw [e,←sum_fiberwise_of_maps_to maps f,←div_eq_inv_mul,div_le_iff₀ hp]
  apply (sum_le_sum t).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end ExteriorSieve
end
