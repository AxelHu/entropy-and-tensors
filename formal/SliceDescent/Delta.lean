import SliceDescent.Carry

/-! Each row of the zero-sum test is 1 minus a (p-1)-st power.
Expand it with labelled factors to avoid multinomial conventions. -/
namespace SliceDescent.Prime
open Finset
noncomputable section
variable {p r d : ℕ} [Fact p.Prime]

abbrev Choice (p d : ℕ) := Option (Fin (p-1) → Fin d)

def mult (t : Choice p d) (j : Fin d) : ℕ :=
  match t with
  | none => 0
  | some f => #{i | f i = j}

def sign (t : Choice p d) : ZMod p :=
  match t with
  | none => 1
  | some _ => -1

omit [Fact p.Prime] in
lemma mult_bound (t : Choice p d) : ∑ j, mult t j ≤ p-1 := by
  cases t with
  | none => simp [mult]
  | some f =>
    simp only [mult]
    rw [sum_card_fiberwise_eq_card_filter]
    simp

lemma expand_row (v : Fin d → ZMod p) :
    (if ∑ j, v j = 0 then (1:ZMod p) else 0) =
      ∑ t : Choice p d, sign t * ∏ j, (v j) ^ mult t j := by
  have e : (∑ j, v j) ^ (p-1) =
      ∑ f : Fin (p-1) → Fin d, ∏ j, (v j) ^ mult (some f) j := by
    conv_lhs => rw [← Fintype.card_fin (p-1),← card_univ,← prod_const,Fintype.prod_sum]
    apply sum_congr rfl
    intro f _
    rw [← prod_fiberwise univ f (fun i => v (f i))]
    apply prod_congr rfl
    intro j _
    rw [mult,← prod_const]
    exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [Fintype.sum_option]
  simp only [show sign (none : Choice p d) = 1 by rfl,
    show ∀ j : Fin d, mult (none : Choice p d) j = 0 from fun _ => rfl,
    show ∀ f : Fin (p-1) → Fin d, sign (some f) = -1 from fun _ => rfl,
    pow_zero,prod_const_one,one_mul,neg_mul,sum_neg_distrib,← e]
  split
  · rename_i h
    rw [h,zero_pow (by have := (Fact.out : p.Prime).one_lt; omega),neg_zero,add_zero]
  · rename_i h
    rw [ZMod.pow_card_sub_one_eq_one h,add_neg_cancel]

def power (t : Fin r → Choice p d) (j : Fin d) : Fin r → ℕ :=
  fun i => mult (t i) j

def term (k : Fin r → ℕ) (a : Digits p r) := ∏ i, (a i) ^ k i

theorem expand_zero (u : Fin d → Digits p r) :
    (if ∑ j, u j = 0 then (1:ZMod p) else 0) =
      ∑ t : Fin r → Choice p d, (∏ i, sign (t i)) * ∏ j, term (power t j) (u j) := by
  have eq : ∑ j, u j = 0 ↔ ∀ i, ∑ j, u j i = 0 := by
    rw [funext_iff]; simp only [sum_apply,Pi.zero_apply]
  rw [if_congr eq rfl rfl]
  have e := Fintype.prod_ite_zero (p := fun i => ∑ j, u j i = 0)
    (f := fun _ : Fin r => (1:ZMod p))
  rw [prod_const_one] at e
  refine Eq.trans (Eq.trans ?_ e.symm) ?_
  · split_ifs <;> rfl
  have row (i : Fin r) := expand_row (fun j => u j i)
  simp_rw [row]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib]
  congr 1
  exact prod_comm

end
end SliceDescent.Prime
