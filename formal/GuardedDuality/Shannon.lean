import GuardedDuality.Law
import GuardedDuality.Formulas
import Mathlib.Tactic.FieldSimp

/-!
# Shannon submodularity for a finite law

Expand the likelihood ratio as a sum over two independent copies
in the same intersection fiber. The cell estimate bounds its mean
by one; the logarithm bound finishes the proof.
-/
namespace GuardedDuality
open scoped Classical
open SecretForcing
noncomputable section

variable {Ω α B : Type*}

namespace Law
variable [Fintype Ω] (u : Law Ω) (f : α → Ω → B) (S T : Set α)

def ratio (x : Ω) :=
  (u.mass f S x * u.mass f T x) / (u.mass f (S ∪ T) x * u.mass f (S ∩ T) x)

lemma expand (x : Ω) :
    u.p x * u.ratio f S T x =
      ∑ y, ∑ z, (u.p y * u.p z / u.mass f (S ∩ T) y) *
        (if matchOn f S x y ∧ matchOn f T x z then u.p x / u.mass f (S ∪ T) x else 0) := by
  rw [ratio, div_eq_mul_inv]
  conv_lhs => arg 2; arg 1; unfold mass
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hs : matchOn f S x y
  · by_cases ht : matchOn f T x z
    · rw [if_pos hs,if_pos ht,if_pos ⟨hs,ht⟩,u.invariant f (hs.mono Set.inter_subset_left)]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · simp [ht]
  · simp [hs]

lemma row_bound (y : Ω) :
    (∑ z, u.p y * u.p z / u.mass f (S ∩ T) y * u.cell f S T y z) ≤ u.p y := by
  have w := u.live f (S ∩ T) y
  calc
    _ ≤ ∑ z, u.p y * (if matchOn f (S ∩ T) y z then u.p z else 0) *
        (u.mass f (S ∩ T) y)⁻¹ := by
      apply Finset.sum_le_sum
      intro z _
      have b := mul_le_mul_of_nonneg_left (u.cell_bound f S T y z)
        (div_pos (mul_pos (u.pos y) (u.pos z)) w).le
      by_cases h : matchOn f (S ∩ T) y z <;> simpa [h,div_eq_mul_inv] using b
    _ = u.p y := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      change u.p y * u.mass f (S ∩ T) y * (u.mass f (S ∩ T) y)⁻¹ = _
      rw [mul_assoc,mul_inv_cancel₀ w.ne',mul_one]

theorem mean_le : (∑ x, u.p x * u.ratio f S T x) ≤ 1 := by
  simp_rw [u.expand f S T]
  rw [Finset.sum_comm,← u.total]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact u.row_bound f S T y

lemma log_bound (x : Ω) :
    u.p x * -Real.log (u.mass f (S ∪ T) x) + u.p x * -Real.log (u.mass f (S ∩ T) x) -
        (u.p x * -Real.log (u.mass f S x) + u.p x * -Real.log (u.mass f T x)) ≤
      u.p x * u.ratio f S T x - u.p x := by
  have p := u.live f S x
  have q := u.live f T x
  have a := u.live f (S ∪ T) x
  have b := u.live f (S ∩ T) x
  have m := Real.log_le_sub_one_of_pos (div_pos (mul_pos p q) (mul_pos a b))
  rw [Real.log_div (mul_pos p q).ne' (mul_pos a b).ne', Real.log_mul p.ne' q.ne',
    Real.log_mul a.ne' b.ne'] at m
  unfold ratio
  linarith only [mul_le_mul_of_nonneg_left m (u.pos x).le]

theorem submod : u.H f (S ∪ T) + u.H f (S ∩ T) ≤ u.H f S + u.H f T := by
  have b := Finset.sum_le_sum (s := Finset.univ) (fun x _ => u.log_bound f S T x)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,u.total] at b
  unfold H
  linarith only [b,u.mean_le f S T]

def rank : Rank α where
  h := u.H f
  empty := u.H_empty f
  mono := u.increasing f
  submod := u.submod f

end Law

lemma submod_profile (r : Rank α) (f : Point → α) :
    Submod (profile r f) := by
  intro S T
  have j : slots f (S ∩ T) ⊆ slots f S ∩ slots f T := by
    simp only [slots, Finset.coe_inter]; exact Set.image_inter_subset _ _ _
  have a : slots f (S ∪ T) = slots f S ∪ slots f T := by simp [slots,Set.image_union]
  unfold profile
  rw [a]
  exact (add_le_add le_rfl (r.mono j)).trans (r.submod _ _)

end
end GuardedDuality
