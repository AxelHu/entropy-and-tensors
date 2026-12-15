import BilinearMoments.Crude

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable {Q : ℝ} {Ω : Type} [Fintype Ω]

def surcharge (m d : ℕ) : ℝ := if d < m then m else (1/2:ℝ)^(d-m)

lemma surcharge_pos (m d : ℕ) : 0 ≤ surcharge m d := by
  unfold surcharge
  split <;> positivity

lemma tangent (hQ : 2 ≤ Q) (x y : ℕ) :
    ((x:ℝ)+1)*Q^y ≤ y*Q^y + Q^x := by
  have hq : 0 < Q := by linarith
  rcases lt_or_ge x y with h|h
  · have h' : (x:ℝ)+1 ≤ y := by exact_mod_cast h
    exact le_trans (mul_le_mul_of_nonneg_right h' (by positivity)) (le_add_of_nonneg_right (by positivity))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have h0 : (d:ℝ)+1 ≤ Q^d :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n := d)) (pow_le_pow_left₀ (by norm_num) hQ d)
  rw [pow_add,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left h0 (show 0 ≤ Q^y by positivity)]

lemma tangent_sum (hQ : 2 ≤ Q) (f : Ω → ℕ) (h : ℕ) :
    ((∑ i, (f i : ℝ)) + Fintype.card Ω)*Q^h ≤
      (Fintype.card Ω:ℝ)*(h*Q^h) + ∑ i, Q^(f i) := by
  have ht := sum_le_sum (s := univ) (fun i _ => tangent hQ (f i) h)
  simpa only [←sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,mul_assoc] using ht

namespace Lines
variable {A : Lines ι l} [Fintype ι]

theorem expected_level (T : A.Race j) (hQ : 2 ≤ Q) (hc : (Fintype.card ι:ℝ) ≤ Q^m)
    (f : Ω → ℕ) (hp : ∑ i, Q^(f i) ≤ (Fintype.card Ω:ℝ) * ∑ i, term Q j A i) :
    ∑ i, (f i:ℝ) ≤ (Fintype.card Ω:ℝ) * (T.level + surcharge m T.gap) := by
  have hq : 0 < Q := by linarith
  have hq' : 1 ≤ Q := by linarith
  unfold surcharge
  split
  next h =>
    have ha := hp.trans (mul_le_mul_of_nonneg_left (crude Q T hq' hc) (by positivity))
    apply le_of_mul_le_mul_right _ (show 0 < Q^(T.level+m) by positivity)
    have ht := tangent_sum hQ f (T.level+m)
    rw [Nat.cast_add] at ht
    linarith only [ht,ha]
  next h =>
    have hb : Q^m * (Q^T.level/Q^T.gap) ≤ (1/2:ℝ)^(T.gap-m)*Q^T.level := by
      rw [one_div,inv_pow,←div_eq_inv_mul,mul_div_assoc',mul_comm (Q^m)]
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hQ (T.gap-m))
        (show 0 ≤ Q^m by positivity)
      rw [←pow_add,Nat.add_sub_of_le (le_of_not_gt h)] at hx
      exact hx
    have ha := hp.trans (mul_le_mul_of_nonneg_left
      ((fine Q T hq' hc).trans (add_le_add le_rfl hb)) (by positivity))
    apply le_of_mul_le_mul_right _ (show 0 < Q^T.level by positivity)
    linarith only [tangent_sum hQ f T.level,ha]
end Lines


end BilinearMoments
end
