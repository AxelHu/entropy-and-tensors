import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Uniformity of mixed block costs without submultiplicativity.
Round all block counts upwards to multiples of one common integer. -/
open Finset
namespace GraphMenus

def Upper (f : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n : ℕ, N ≤ n → f n ≤ n*(r+ε)

variable {J : Type*} [Fintype J]

def ray (v : J → ℕ) (m : ℕ) (j : J) := m*v j
def size (v : J → ℕ) := ∑ j, v j

theorem round_up {D n : ℕ} (hD : 0 < D) (hn : D ≤ n) (v : J → ℕ) (hv : size v = n) :
    ∃ (m : ℕ) (w : J → Fin (D+1)),
      n/D ≤ m ∧ D*m ≤ 2*n ∧ v ≤ ray (fun j => (w j).val) m ∧
      m * size (fun j => (w j).val) ≤ n + m * Fintype.card J := by
  let m := n/D + 1
  have hm : 0 < m := Nat.succ_pos _
  have ht : ∀ j, v j / m < D := by
    intro j
    rw [Nat.div_lt_iff_lt_mul hm]
    have h := single_le_sum (f := v) (fun i _ => Nat.zero_le _) (mem_univ j)
    rw [← show size v = ∑ i, v i by rfl,hv] at h
    exact h.trans_lt (Nat.lt_mul_div_succ n hD)
  let w : J → Fin (D+1) := fun j => ⟨v j / m + 1,Nat.succ_lt_succ (ht j)⟩
  refine ⟨m,w,Nat.le_succ _,?_,?_,?_⟩
  · unfold m
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le n D
    omega
  · exact fun j => (Nat.lt_mul_div_succ (v j) hm).le
  · have hs := sum_le_sum (s := univ) (fun j (_ : j ∈ univ) =>
      show m * ((w j).val) ≤ v j + m by
        simp only [w, mul_add,mul_one]
        exact Nat.add_le_add_right (Nat.mul_div_le (v j) m) _)
    rw [← mul_sum] at hs
    have e : ∑ j, (v j + m) = n+m * Fintype.card J := by
      unfold size at hv
      rw [sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_comm]
    rw [e] at hs
    exact hs

theorem ray_net {C : (J → ℕ) → ℝ} {R : ℝ}
    (rays : ∀ w, Upper (fun m => C (ray w m)) (R*size w)) (D : ℕ) :
    ∃ L : ℕ, ∀ (w : J → Fin (D+1)) (m : ℕ), L ≤ m →
      C (ray (fun j => (w j).val) m) ≤ m*(R*size (fun j => (w j).val)+1) := by
  classical
  have h := fun w : J → Fin (D+1) => rays (fun j => (w j).val) 1 one_pos
  let b : (J → Fin (D+1)) → ℕ := fun w => (h w).choose
  refine ⟨∑ w, b w, fun w m hm => (h w).choose_spec _ (le_trans ?_ hm)⟩
  exact single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ w)

theorem uniform {C : (J → ℕ) → ℝ} {R : ℝ} (pos : 0 ≤ R)
    (mono : Monotone C) (rays : ∀ w, Upper (fun m => C (ray w m)) (R*size w))
    {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ (n : ℕ), N ≤ n → ∀ v, size v = n → C v ≤ n*(R+ε) := by
  set K := (Fintype.card J : ℝ)
  obtain ⟨D,hD⟩ := exists_nat_gt (2*(R*K+1)/ε)
  have hd : (0:ℝ) < D := lt_trans (by unfold K; positivity) hD
  have hd' : 0 < D := by exact_mod_cast hd
  obtain ⟨L,hL⟩ := ray_net rays D
  refine ⟨max D (L*D),fun n hn v hv => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  obtain ⟨m,w,hm,ht,hv',hs⟩ := round_up hd' h1 v hv
  have hw := (mono hv').trans (hL w m (le_trans ((Nat.le_div_iff_mul_le hd').mpr h2) hm))
  have h3 : (D:ℝ)*m ≤ 2*n := by exact_mod_cast ht
  have h4 : (m:ℝ)*size (fun j => (w j).val) ≤ n + m*K := by unfold K; exact_mod_cast hs
  have h5 := (div_lt_iff₀ he).mp hD
  have he' : (m:ℝ)*(R*K+1) ≤ n*ε := by
    linarith only [mul_le_mul_of_nonneg_right h3 he.le,
      mul_le_mul_of_nonneg_right h5.le (Nat.cast_nonneg (α := ℝ) m)]
  linarith only [hw, he',mul_le_mul_of_nonneg_left h4 pos]
end GraphMenus
