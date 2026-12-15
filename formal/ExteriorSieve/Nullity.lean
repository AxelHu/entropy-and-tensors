import ExteriorSieve.Incidence
import ExteriorSieve.Measures
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι] {s t : Finset ι} {i : ι}
  {r T : ℕ} {H : ι → Submodule K V}

def nulls (H : ι → Submodule K V) (h : ℕ) (f : Alt K V h →ₗ[K] W) : Finset ι :=
  {i | strip (H i) h ≤ f.ker}

def nullLaw (W : Type) [AddCommGroup W] [Module K W] (H : ι → Submodule K V)
    (h : ℕ) := uniformLaw (nulls (W := W) H h)

def price (K : Type) [Field K] (W : Type) [AddCommGroup W] [Module K W] (r h : ℕ) :=
  (Nat.card K : ℝ) ^ (r.choose h * finrank K W)

def toll (W : Type) [AddCommGroup W] [Module K W] (H : ι → Submodule K V)
    (h : ℕ) (i j : ι) :=
  if j = i then (1:ℝ) else price K W (cod (H j ⊔ H i)) h

lemma null_nonneg (s : Finset ι) : 0 ≤ nullLaw W H h s := by
  unfold nullLaw uniformLaw
  positivity

variable [Finite K] [FiniteDimensional K W] [FiniteDimensional K V]

omit [FiniteDimensional K W] in
lemma price_ge : 1 ≤ price K W r h := by
  have p : 1 ≤ (Nat.card K : ℝ) := by exact_mod_cast (Nat.card_pos (α := K))
  exact one_le_pow₀ p

omit [FiniteDimensional K W] [FiniteDimensional K V] [Fintype ι] in
lemma toll_ge (i j : ι) : 1 ≤ toll W H h i j := by
  unfold toll
  split
  · exact le_refl _
  · exact price_ge

lemma null_hit (s : Finset ι) :
    hit (nullLaw W H h) s =
      (vanishing W (total s H h) : ℝ) / Nat.card (Alt K V h →ₗ[K] W) := by
  haveI : Finite (Alt K V h →ₗ[K] W) := Module.finite_of_finite K
  have eq (f : Alt K V h →ₗ[K] W) : s ⊆ nulls H h f ↔ total s H h ≤ f.ker := by
    rw [joint]
    simp [subset_iff,nulls]
  unfold nullLaw vanishing
  rw [uniform_hit]
  simp only [eq]

lemma null_direct (hr : ∀ i, cod (H i) = r) (hs : Free s H h) :
    hit (nullLaw W H h) s = (price K W r h)⁻¹ ^ s.card := by
  haveI : Finite (Alt K V h →ₗ[K] W) := Module.finite_of_finite K
  have p : 0 < (price K W r h) := lt_of_lt_of_le (by norm_num) price_ge
  have hm : 0 < (Nat.card (Alt K V h →ₗ[K] W) : ℝ) := by exact_mod_cast Nat.card_pos
  have e := direct_count (W := W) hs
  simp only [hr,sum_const,smul_eq_mul, mul_assoc, mul_comm s.card, pow_mul] at e
  rw [null_hit,inv_pow,div_eq_iff hm.ne',mul_comm ((price K W r h ^ s.card)⁻¹),
    ←div_eq_mul_inv,eq_div_iff (pow_ne_zero s.card p.ne')]
  unfold price
  rw [pow_mul]
  exact_mod_cast e

lemma null_more (hr : ∀ i, cod (H i) = r) (hs : Free s H h) (hi : i ∉ s) :
    hit (nullLaw W H (h+1)) (insert i s) =
      (price K W r (h+1))⁻¹ ^ (insert i s).card * ∏ j ∈ s, toll W H (h+1) i j := by
  have p : 0 < (price K W r (h+1)) := lt_of_lt_of_le (by norm_num) price_ge
  have e := extension_count (W := W) hs (H i)
  rw [hr] at e
  have ec :
      hit (nullLaw W H (h+1)) (insert i s) * price K W r (h+1) =
      hit (nullLaw W H (h+1)) s * ∏ j ∈ s, toll W H (h+1) i j := by
    have z : (∏ j ∈ s, toll W H (h+1) i j) = (Nat.card K : ℝ) ^
        ((∑ j ∈ s, (cod (H j ⊔ H i)).choose (h+1)) * finrank K W) := by
      rw [Finset.sum_mul,←prod_pow_eq_pow_sum]
      exact prod_congr rfl fun j hj => if_neg (by rintro rfl; exact hi hj)
    rw [z,null_hit,null_hit]
    unfold total
    rw [hull_insert,sup_comm,div_mul_eq_mul_div,div_mul_eq_mul_div]
    unfold price
    congr 1
    exact_mod_cast e
  rw [null_direct (W := W) hr (raise hs)] at ec
  rw [←eq_div_iff p.ne'] at ec
  rw [ec,card_insert_of_notMem hi,pow_succ,div_eq_mul_inv,mul_right_comm]

end ExteriorSieve
end
