import ExteriorSieve.Flux

noncomputable section
namespace ExteriorSieve
open Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {s t : Finset ι} {f : Finset ι → ℝ}
  {i : ι} {a b : ℝ} {G F : Finset ι → Prop}

variable {w : ι → ι → ℝ}

def premium (a : ℝ) (w : ι → ι → ℝ) (e : Edge ι) :=
  a * (3*a)^e.1.card * ((∏ i ∈ e.1, w e.2 i) - 1)

lemma tilt (ha : 0 ≤ a) (hw : ∀ i j, 1 ≤ w i j)
    {p : Finset ι → ℝ}
    (law : ∀ e, boundary G e → hit p (enlarged e) =
      a^(enlarged e).card * ∏ i ∈ e.1, w e.2 i) :
    flux G p ≤ baseFlux G a + ∑ e, premium a w e := by
  unfold flux baseFlux
  rw [←sum_add_distrib]
  apply sum_le_sum
  rintro ⟨s,i⟩ _
  by_cases h : boundary G (s,i)
  · have hi := outside h
    rw [if_pos h,if_pos h,law _ h]
    simp only [premium,enlarged,card_insert_of_notMem hi,pow_succ,mul_pow]
    exact le_of_eq (by ring)
  · rw [if_neg h,if_neg h,zero_add]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_prod (fun _ _ => hw _ _)))

lemma premium_total (w : ι → ι → ℝ) (a : ℝ) :
    (∑ e, premium a w e) =
    ∑ i, a * ((∏ j, (1 + 3*a*w i j)) - ∏ _j : ι, (1 + 3*a)) := by
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [prod_one_add,prod_one_add, powerset_univ,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [premium,prod_mul_distrib,prod_const]
  ring

lemma premium_local (ha : 0 ≤ a) (hw : ∀ j, 1 ≤ w i j)
    (bound : a * (∑ j, (w i j - 1)) ≤ b) :
    ((∏ j, (1 + 3*a*w i j)) - ∏ _j : ι, (1 + 3*a)) ≤
    Real.exp (3*a*Fintype.card ι) * (Real.exp (3*b) - 1) := by
  let A := ∏ _j : ι, (1 + 3*a)
  have h (j) : 0 ≤ w i j - 1 := sub_nonneg.mpr (hw j)
  have hn : 0 ≤ b := le_trans (mul_nonneg ha (sum_nonneg fun j _ => h j)) bound
  have u : A ≤ Real.exp (3*a*Fintype.card ι) := by
    rw [show 3*a*Fintype.card ι = ∑ _j : ι, 3*a by simp [mul_comm],Real.exp_sum]
    exact prod_le_prod (fun _ _ => by positivity) fun _ _ => by
      simpa [add_comm] using Real.add_one_le_exp (3*a)
  have eq : (∏ j, (1 + 3*a*w i j)) ≤ A * Real.exp (3*b) := by
    have z : (∑ j, 3*a*(w i j - 1)) ≤ 3*b := by
      rw [←mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left bound (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr z) (show 0 ≤ A by unfold A; positivity))
    unfold A
    rw [Real.exp_sum, ←prod_mul_distrib]
    apply prod_le_prod
    · intro j _
      have v : 0 ≤ w i j := zero_le_one.trans (hw j)
      positivity
    · intro j _
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (3*a*(w i j - 1))) (by positivity))
      linarith [mul_nonneg (sq_nonneg a) (h j)]
  refine le_trans (sub_le_sub eq (le_refl A)) ?_
  rw [←mul_sub_one]
  exact mul_le_mul_of_nonneg_right u (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

end ExteriorSieve
end
