import PriceDigits.Binomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Each additional p-adic layer can pay for only one carry at the largest slot. -/
noncomputable section
namespace PriceDigits
open Multiplicative
open scoped Classical

variable {E T W R : Type*} [LinearOrder T] [AddCommGroup W] [CommRing R] [Fintype E]
  {p : ℕ} [Fact p.Prime]

def capacity (p : ℕ) (f : E → W) (key : E → T) (w : E → ℝ) :=
  ∑ i, if Active f key i then (p - 1) • w i else 0

def live (δ : Multiplicative W →* R) (f : E → W) (s : Multiset E) :=
  (s.map fun i => inc δ (f i)).prod

theorem adicBound (δ : Multiplicative W →* R)
    (f : E → W) (key : E → T) (w : E → ℝ)
    (nonneg : ∀ i, 0 ≤ w i)
    (mono : ∀ i j, key i < key j → w i ≤ w j)
    (carry : ∀ i, p • f i = 0 ∨
      ∃ j, key i < key j ∧ f j = p • f i ∧ w j = p • w i)
    (M : ℝ) (pos : 0 ≤ M) (lim : ∀ i, f i ≠ 0 → w i ≤ M)
    (b : ℕ) (a : R) (kill : a * (p:R)^(b+1) = 0)
    (s : Multiset E) (nz : a * live δ f s ≠ 0) :
    (s.map w).sum ≤ capacity p f key w + b • ((p-1) • M) := by
  let r := fun i => fuel key i + 1
  let D := fun s : Multiset E => (s.map r).sum
  suffices ∀ n, ∀ t : Multiset E, D t = n →
      ∀ b : ℕ, ∀ a : R, a * (p:R)^(b+1) = 0 → a * live δ f t ≠ 0 →
      (t.map w).sum ≤ capacity p f key w + b • ((p-1) • M) from
    this _ _ rfl b a kill nz
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht k u hk hn
    subst n
    by_cases inactive : ∃ i ∈ t, ¬Active f key i
    · obtain ⟨i,hi,off⟩ := inactive
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hi
      rw [live,Multiset.map_cons,Multiset.prod_cons,mul_left_comm] at hn
      obtain ⟨j,lt,hj⟩ := exchange f key off δ _ hn
      have decr : D (j ::ₘ v) < D (i ::ₘ v) := by simpa [D,r] using earlier key lt
      have ha := ih _ decr _ rfl k u hk
        (by rw [live,Multiset.map_cons,Multiset.prod_cons,mul_left_comm]; exact hj)
      simp only [Multiset.map_cons,Multiset.sum_cons] at ha ⊢
      exact le_trans (add_le_add_left (mono _ _ lt) _) ha
    push Not at inactive
    by_cases many : ∃ i, p ≤ t.count i
    · obtain ⟨i,hi⟩ := many
      obtain ⟨v,eq⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp hi)
      rw [eq] at hn ⊢
      rw [live,Multiset.map_add, Multiset.map_replicate,Multiset.prod_add,
        Multiset.prod_replicate] at hn
      have fi : f i ≠ 0 := by
        intro z
        simp [z,inc,(Fact.out : p.Prime).ne_zero] at hn
      obtain ⟨z,hz⟩ := carry_eq p δ (f i)
      change u * (inc δ (f i) ^ p * live δ f v) ≠ 0 at hn
      by_cases ok : u * (inc δ (p • f i) * live δ f v) ≠ 0
      · rcases carry i with eq0|⟨j,lt,hf,hw⟩
        · simp [eq0,inc] at ok
        rw [← hf] at ok
        have decr : D (j ::ₘ v) < D t := by
          have h1 : r j < r i := Nat.add_lt_add_right (earlier key lt) 1
          have h2 : r i ≤ p * r i := Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
          rw [eq]
          simpa [D] using h1.trans_le h2
        have ha := ih _ decr _ rfl k u hk (by simpa [live] using ok)
        simpa [hw] using ha
      push Not at ok
      have sur : (u*p) * live δ f (i ::ₘ v) ≠ 0 := by
        intro e
        rw [live,Multiset.map_cons,Multiset.prod_cons] at e
        change u * p * (inc δ (f i) * live δ f v) = 0 at e
        rw [hz] at ok
        apply hn
        linear_combination ok - (1 + inc δ (f i) * z) * e
      have decr : D (i ::ₘ v) < D t := by
        have h1 : r i < p * r i := by
          have hp := (Fact.out : p.Prime).one_lt
          have hr : 0 < r i := Nat.succ_pos _
          simpa using Nat.mul_lt_mul_of_pos_right hp hr
        rw [eq]
        simpa [D] using h1
      cases k with
      | zero => simp only [zero_add,pow_one] at hk; exact False.elim (sur (by rw [hk,zero_mul]))
      | succ k =>
        have ha := ih _ decr _ rfl k (u*p) (by rw [mul_assoc,← pow_succ']; exact hk) sur
        have le : (p-1) • w i ≤ (p-1) • M := by
          simp only [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (lim i fi) (by positivity)
        simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,
          Multiset.sum_replicate,Multiset.map_cons,Multiset.sum_cons,succ_nsmul] at ha ⊢
        have eqw : p • w i = (p-1) • w i + w i := by
          rw [← succ_nsmul,Nat.sub_add_cancel (Fact.out : p.Prime).pos]
        rw [eqw]
        linarith
    push Not at many
    refine le_trans ?_ (le_add_of_nonneg_right (nsmul_nonneg (nsmul_nonneg pos _) _))
    rw [bill]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ t
    · rw [if_pos (inactive i hi)]
      simp only [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by specialize many i;omega))
        (nonneg i)
    · rw [Multiset.count_eq_zero.mpr hi,zero_smul]
      split
      · exact nsmul_nonneg (nonneg i) _
      · rfl

theorem bound [CharP R p] (δ : Multiplicative W →* R)
    (f : E → W) (key : E → T) (w : E → ℝ)
    (nonneg : ∀ i, 0 ≤ w i)
    (mono : ∀ i j, key i < key j → w i ≤ w j)
    (carry : ∀ i, p • f i = 0 ∨
      ∃ j, key i < key j ∧ f j = p • f i ∧ w j = p • w i)
    (s : Multiset E) (nz : (s.map fun i => inc δ (f i)).prod ≠ 0) :
    (s.map w).sum ≤ capacity p f key w := by
  have a := adicBound δ f key w nonneg mono carry (∑ i, w i)
    (Finset.sum_nonneg fun i _ => nonneg i)
    (fun i _ => Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i))
    0 1 (by simp) s (by simpa [live] using nz)
  simpa using a

end PriceDigits
