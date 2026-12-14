import CyclicCovers.Uniform

/-! A bound on any minimum threshold cost from the integer coupling. -/
namespace CyclicCovers
open Finset
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
variable {l : Vec I} {m : ℕ} {f : Coef I} {L : ℤ} {i : I}

def price (w : I → V → ℕ) (a : Vec I) : ℤ :=
  ∑ i, ∑ v, if a i < (w i v : ℤ) then 1 else 0

def Bound (w : I → V → ℕ) (m : ℕ) (C : ℤ) : Prop :=
  ∀ a : Vec I, (∀ i, 0 ≤ a i) → ∑ i, a i = (m:ℤ) → C ≤ price w a

lemma slot_estimate (h : Singlet l m f) (hi : 0 ≤ l i) (hp : 0 < L)
    (he : l i = L ∨ l i = L-1) (n : ℕ) :
    L*(L+1)*below l f i n ≤ total l f * ((2*L - l i) * n) := by
  apply (mul_le_mul_of_nonneg_left (below_le h hi n) (by positivity : 0 ≤ L*(L+1))).trans
  rw [marginal_total h hi]
  rcases he with e|e <;> rw [e] <;> exact le_of_eq (by ring)

lemma weighted (w : I → V → ℕ) (l : Vec I) (f : Coef I) :
    ∑ a ∈ box l, mass l f a * price w a = ∑ i, ∑ v, below l f i (w i v) := by
  simp only [price,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem coupled_bound {w : I → V → ℕ} {C : ℤ} (hb : Bound w m C)
    (hl : Admissible l m) (hp : 0 < L) (hk : ∀ i, l i = L ∨ l i = L-1) :
    L*(L+1)*C ≤ ∑ i, (2*L - l i) * ∑ v, (w i v : ℤ) := by
  obtain ⟨g,hg⟩ := singlet hl
  have h₁ : total l g * C ≤ ∑ a ∈ box l, mass l g a * price w a := by
    rw [total,sum_mul]
    apply sum_le_sum
    intro a ha
    by_cases e : g a = 0
    · simp [mass,e]
    exact mul_le_mul_of_nonneg_left
      (hb a (fun i => (box_iff.mp ha i).1) (hg.degree e)) (mass_nn _ _ _)
  rw [weighted] at h₁
  apply le_of_mul_le_mul_left _ (total_pos hg)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ L*(L+1))).trans
  simp only [mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro v _
  exact slot_estimate hg (hl.1 i).1 hp (hk i) _

end CyclicCovers
