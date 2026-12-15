import ExteriorSieve.Flux

noncomputable section
namespace ExteriorSieve
open Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {s t : Finset ι} {f : Finset ι → ℝ}
  {i : ι} {a b : ℝ} {G F : Finset ι → Prop}

variable {T : ℕ} {ε : ℝ}

def failures (G : Finset ι → Prop) (j : ℕ) : Finset (Finset ι) :=
  {s : Finset ι | s.card = j ∧ ¬ G s}

lemma mass_by_size (G : Finset ι → Prop) (a : ℝ) (T : ℕ) :
    badMass (fun t => t.card ≤ T ∧ ¬G t) a =
    ∑ j ∈ range (T+1), ((failures G j).card : ℝ) * (6*a)^j := by
  let P := fun s : Finset ι => s.card ≤ T ∧ ¬G s
  let F := univ.filter P
  have eq : badMass P a = ∑ s ∈ F, (6*a)^s.card := by
    rw [show F = univ.filter P from rfl, sum_filter]
    unfold badMass
    apply sum_congr rfl
    intro s _
    by_cases p : P s
    · rw [if_pos p,if_pos p]
    · rw [if_neg p,if_neg p]
  rw [eq]
  have h : ∀ s ∈ F, s.card ∈ range (T+1) := fun s u =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp u).2.1)
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro j hj
  have ht : j ≤ T := Nat.le_of_lt_succ (mem_range.mp hj)
  have eq : F.filter (fun s => s.card = j) = failures G j := by
    ext s
    simp only [F,P,failures,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨⟨_,p⟩,q⟩ => ⟨q,p⟩, fun ⟨q,p⟩ => ⟨⟨q.le.trans ht,p⟩,q⟩⟩
  rw [eq,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun _ hs => by rw [(mem_filter.mp hs).2.1]

lemma mass_tail (ha : 0 ≤ a) (he : 0 ≤ ε)
    (bad : ∀ j < T, ((failures G j).card : ℝ) ≤
      ε * ((Fintype.card ι : ℝ)^j / j.factorial)) :
    badMass (fun t => t.card ≤ T ∧ ¬G t) a ≤
      ε * Real.exp (6*a*Fintype.card ι) + (6*a*Fintype.card ι)^T / T.factorial := by
  rw [mass_by_size,sum_range_succ]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (by positivity) T) he)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    refine le_trans (mul_le_mul_of_nonneg_right (bad j (mem_range.mp hj)) (by positivity)) ?_
    rw [mul_pow]
    exact le_of_eq (by ring)
  · have h : (failures G T).card ≤ (Fintype.card ι).choose T := by
      rw [←card_univ,←card_powersetCard]
      apply card_le_card
      exact fun t ht => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp ht).2.1⟩
    have z : ((failures G T).card : ℝ) ≤ ((Fintype.card ι).choose T : ℝ) := by
      exact_mod_cast h
    refine le_trans (mul_le_mul_of_nonneg_right
      (z.trans (Nat.choose_le_pow_div T (Fintype.card ι))) (by positivity)) ?_
    rw [mul_pow]
    exact le_of_eq (by ring)

lemma exit_budget (ha : 0 ≤ a) (he : 0 ≤ ε)
    (stop : ∀ t, G t → t.card < T)
    (bad : ∀ j < T, ((failures G j).card : ℝ) ≤
      ε * ((Fintype.card ι : ℝ)^j / j.factorial)) :
    baseFlux G a ≤
      ε * Real.exp (6*a*Fintype.card ι) + (6*a*Fintype.card ι)^T / T.factorial := by
  apply le_trans _ (mass_tail ha he bad)
  refine flux_bad ha ?_
  rintro ⟨s,i⟩ h
  refine ⟨?_,h.2⟩
  exact (card_insert_le _ _).trans (stop _ h.1)

end ExteriorSieve
end
