import CommutingGraph.Closure
import Mathlib.Data.Nat.Factorization.Basic

/-! One nontrivial scaling uses at least one prime factor; a prime divisor always suffices for one step. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

def height (m n : ℕ) := (m*n).primeFactorsList.length

def allowed (k m n : ℕ) := 0 < m ∧ 0 < n ∧ k ≤ height m n

def layer (k : ℕ) : Set Profile :=
  insert 0 {w | ∃ (A : FG) (m n : ℕ), allowed k m n ∧ A.law m n = w}

lemma layer_zero : layer 0 = insert 0 models := by
  ext w
  simp [layer,models,allowed,and_assoc]

lemma layer_le (k : ℕ) : layer k ⊆ insert 0 models := by
  apply Set.insert_subset_insert
  rintro _ ⟨A,m,n,⟨hm,hn,_⟩,rfl⟩
  exact ⟨A,m,n,hm,hn,rfl⟩

variable {a b m n k : ℕ}

lemma height_mul (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    height (m*a) (n*b) = height m n + height a b := by
  unfold height
  rw [mul_mul_mul_comm,(Nat.perm_primeFactorsList_mul
    (Nat.mul_pos hm hn).ne' (Nat.mul_pos ha hb).ne').length_eq,List.length_append]

lemma height_pos (h : 1 < a*b) : 0 < height a b := by
  rw [height,List.length_pos_iff,Nat.primeFactorsList_ne_nil]
  exact h

lemma allowed_exists (k : ℕ) : ∃ m n, allowed k m n := by
  induction k with
  | zero => exact ⟨1,1,by simp [allowed]⟩
  | succ k ih =>
    obtain ⟨m,n,hm,hn,hk⟩ := ih
    refine ⟨m*2,n*1,by positivity,by positivity,?_⟩
    rw [height_mul hm hn (by decide) (by decide)]
    exact Nat.add_le_add hk (height_pos (by decide))

lemma peel_prime (h : allowed (k+1) a b) :
    ∃ m n r s, allowed k m n ∧ 0 < r ∧ 0 < s ∧ 1 < r*s ∧ m*r = a ∧ n*s = b := by
  obtain ⟨ha,hb,hh⟩ := h
  have he : a*b ≠ 1 := by
    rintro ht
    simp [height,ht] at hh
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  rcases hp.dvd_mul.mp hd with ⟨m,hm⟩|⟨n,hn⟩
  · rw [mul_comm] at hm
    subst a
    have hm' : 0 < m := Nat.pos_of_mul_pos_right ha
    refine ⟨m,b,p,1,⟨hm',hb,?_⟩,hp.pos,by decide,by simpa using hp.one_lt,rfl,mul_one _⟩
    have hi := height_mul hm' hb hp.pos (Nat.zero_lt_one)
    rw [mul_one] at hi
    rw [hi,show height p 1 = 1 by simp [height,Nat.primeFactorsList_prime hp]] at hh
    omega
  rw [mul_comm] at hn
  subst b
  have hn' : 0 < n := Nat.pos_of_mul_pos_right hb
  refine ⟨a,n,1,p,⟨ha,hn',?_⟩,by decide,hp.pos,by simpa using hp.one_lt,mul_one _,rfl⟩
  have hi := height_mul ha hn' (Nat.zero_lt_one) hp.pos
  rw [mul_one] at hi
  rw [hi,show height 1 p = 1 by simp [height,Nat.primeFactorsList_prime hp]] at hh
  omega

end CommutingGraph
