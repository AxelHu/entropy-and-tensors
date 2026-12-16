import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Sparse tests. A finite list costs at most one bit of cardinality per test. -/
open Finset
namespace PrunedPins
set_option maxHeartbeats 1200000

open Metric
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def B : ℕ := 1024

theorem b_mul : 1 < B := by decide
theorem b_pos : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by decide)
theorem b_gt : 1 < (B:ℝ) := by exact_mod_cast b_mul

def band (a : Bool) : ℝ := if a then 1 else 3

def Hits (a : Bool) (z : ℝ) : Prop :=
  ∃ k : ℤ, band a < 5*(z-k) ∧ 5*(z-k) < band a + 1

theorem band_bounds (a : Bool) : 1 ≤ band a ∧ band a ≤ 3 := by
  cases a <;> norm_num [band]

theorem exclusive {z : ℝ} (h : Hits true z) : ¬Hits false z := by
  rintro ⟨k,u,v⟩
  obtain ⟨l,a,b⟩ := h
  norm_num [band] at u v a b
  rcases lt_or_ge k l with e|e
  · have d : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
    linarith
  · have d : (l:ℝ) ≤ k := by exact_mod_cast e
    linarith

theorem miss_near (a : Bool) {z : ℝ} {i : ℤ}
    (u : -1 < 5*(z-i)) (v : 5*(z-i) < 1) : ¬Hits a z := by
  rintro ⟨k,r,s⟩
  obtain ⟨p,q⟩ := band_bounds a
  rcases lt_or_ge k i with e|e
  · have d : (k:ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
    linarith
  · have d : (i:ℝ) ≤ k := by exact_mod_cast e
    linarith

theorem one_cut {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ 2*T.card ∧ ∃ b, ∀ x ∈ T, ¬ Hits b (f x) := by
  classical
  let p := fun x => Hits true (f x)
  have hc : (S.filter p).card + (S.filter fun x => ¬p x).card = S.card :=
    card_filter_add_card_filter_not p
  by_cases h : S.card ≤ 2*(S.filter p).card
  · exact ⟨_,filter_subset p S,h,false,fun _ hx => exclusive (mem_filter.mp hx).2⟩
  · exact ⟨_,filter_subset (fun x => ¬p x) S,by omega,true,fun _ hx => (mem_filter.mp hx).2⟩

theorem prune {α : Type*} (S : Finset α) (f : ℕ → α → ℝ) (N : ℕ) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ 2^N*T.card ∧
      ∀ i < N, ∃ b, ∀ x ∈ T, ¬ Hits b (f i x) := by
  induction N with
  | zero => exact ⟨S,Subset.rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨U,g,t,h⟩ := ih
    obtain ⟨V,j,p,q⟩ := one_cut U (f n)
    refine ⟨V,Subset.trans j g,t.trans ?_,?_⟩
    · rw [pow_succ,mul_assoc]; exact Nat.mul_le_mul_left _ p
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · exact q
      obtain ⟨a,b⟩ := h i hl
      exact ⟨a,fun _ hx => b _ (j hx)⟩

def task (m : ℕ) := m.factorization 2

theorem syndetic (j n : ℕ) : ∃ m, n ≤ m ∧ m ≤ n + 2^(j+1) ∧ task m = j := by
  let d := 2^j
  have hd : 0 < d := by unfold d; positivity
  let k := n/(2*d)
  have h₁ : k*(2*d) ≤ n := Nat.div_mul_le_self n (2*d)
  have h₂ : n < k*(2*d)+2*d := by
    have h := Nat.mod_add_div' n (2*d)
    have h' := Nat.mod_lt n (show 0 < 2*d by omega)
    unfold k
    omega
  have hh (u : ℕ) : task (2^j*(2*u+1)) = j := by
    have h : ¬2 ∣ 2*u+1 := by omega
    rw [task,Nat.factorization_mul (pow_ne_zero _ (by decide)) (by omega),
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
      Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd h]
    simp
  by_cases e : n ≤ d*(2*k+1)
  · refine ⟨_,e,?_,hh k⟩
    rw [pow_succ]; change d*(2*k+1) ≤ n + d*2
    nlinarith
  · refine ⟨d*(2*(k+1)+1),?_,?_,hh (k+1)⟩
    · nlinarith
    · rw [pow_succ]; change d*(2*(k+1)+1) ≤ n + d*2
      nlinarith

end PrunedPins
