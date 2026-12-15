import PricedCover.Extension

/-! An integer distribution of teams and the incidence double count. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] {J : Type} [Fintype J] (draw : J → Finset I)

def hits (i : I) := ∑ j, if i ∈ draw j then 1 else 0

lemma across (f : I → ℕ) :
    (∑ j, ∑ i ∈ draw j, f i) = ∑ i, hits draw i * f i := by
  have e (j) : (∑ i ∈ draw j, f i) = ∑ i, if i ∈ draw j then f i else 0 := by
    rw [←sum_filter];simp
  simp_rw [e,hits,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

variable [Nonempty J]

omit [Nonempty J] in
lemma incidence (x : I → ℕ) {F : Family I} (inF : ∀ j, draw j ∈ F) :
    (∑ i, hits draw i * x i) ≤ Fintype.card J * gain F x := by
  rw [←across,←card_univ,←Nat.cast_id (univ : Finset J).card,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum (fun j _ => le_sup (f:=fun s => ∑ i ∈ s, x i) (inF j))

lemma fractional_cover (a b : I → V → ℕ) {F : Family I} (inF : ∀ j, draw j ∈ F)
    (ok : ∀ i v, Fintype.card J * a i v ≤ hits draw i * b i v) :
    Covers F (Prices a) b := by
  intro e
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=J))
  unfold Prices
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => ok i (e i))).trans (incidence draw (fun i => b i (e i)) inF)

lemma average_round (w r n : I → ℕ) {D : ℕ}
    (ok : ∀ i, Fintype.card J * (D * w i) ≤ hits draw i * r i) :
    ∃ j, D * (∑ i, w i * n i) ≤ ∑ i ∈ draw j, r i * n i := by
  by_contra! h
  have small := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h j)
  rw [across draw (fun i => r i * n i),sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_id,mul_sum,mul_sum] at small
  apply (not_le.mpr small)
  apply sum_le_sum
  intro i _
  simpa only [mul_assoc] using Nat.mul_le_mul_right (n i) (ok i)

end
end PricedCover
