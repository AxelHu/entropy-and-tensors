import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integer comparison profiles for two nested families of flags. -/
namespace FlagPacking
open Finset

def u (b c i : ℕ) := c * c.choose i * (b-1).choose i
def v (b c i : ℕ) := i * c.choose i * b.choose i
def U (b c i : ℕ) := ∑ j ∈ range (i+1), u b c j
def V (b c i : ℕ) := ∑ j ∈ range (i+1), v b c j
def A (b c i : ℕ) := ∑ j ∈ range i, U b c j
def B (b c i : ℕ) := ∑ j ∈ range i, V b c j

@[simp] lemma U_zero (b c : ℕ) : U b c 0 = c := by simp [U,u]
@[simp] lemma V_zero (b c : ℕ) : V b c 0 = 0 := by simp [V,v]
@[simp] lemma A_zero (b c : ℕ) : A b c 0 = 0 := by simp [A]
@[simp] lemma B_zero (b c : ℕ) : B b c 0 = 0 := by simp [B]
lemma U_succ (b c i : ℕ) : U b c (i+1) = U b c i + u b c (i+1) :=
  sum_range_succ _ _
lemma V_succ (b c i : ℕ) : V b c (i+1) = V b c i + v b c (i+1) :=
  sum_range_succ _ _
lemma A_succ (b c i : ℕ) : A b c (i+1) = A b c i + U b c i :=
  sum_range_succ _ _
lemma B_succ (b c i : ℕ) : B b c (i+1) = B b c i + V b c i :=
  sum_range_succ _ _

variable {b c i : ℕ}

lemma incidence₁ (hb : 0 < b) (c i : ℕ) :
    b*(c-i)*u b c i = c*(i+1)*v b c (i+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  unfold u v
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  calc
    _ = c * (c.choose i * (c-i)) * ((d+1) * d.choose i) := by ring
    _ = _ := by rw [← Nat.choose_succ_right_eq, Nat.add_one_mul_choose_eq]; ring

lemma incidence₂ (hb : 0 < b) (c i : ℕ) :
    c*(b-i)*v b c i = b*i*u b c i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  unfold u v
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  calc
    _ = c * i * c.choose i * ((d+1).choose i * (d+1-i)) := by ring
    _ = _ := by rw [← Nat.choose_mul_succ_eq]; ring

lemma model₁ (hb : 0 < b) (h : i ≤ c) :
    b*((c-i)*U b c i + A b c i) + c*B b c (i+1) = c*(i+1)*V b c (i+1) := by
  induction i with
  | zero =>
    have d := incidence₁ hb c 0
    simp [V_succ,B_succ]
    simpa [u,mul_assoc] using d
  | succ i ih =>
    have s := ih (by omega)
    have d : c-i = (c-(i+1))+1 := by omega
    rw [d] at s
    rw [U_succ,A_succ,B_succ,V_succ b c (i+1)]
    linarith only [s,incidence₁ hb c (i+1)]

lemma model₂ (hb : 0 < b) (h : i ≤ b) (c : ℕ) :
    c*((b-i)*V b c i + B b c i) + b*A b c i = b*i*U b c i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have s := ih (by omega)
    have d : b-i = (b-(i+1))+1 := by omega
    rw [d] at s
    rw [V_succ,A_succ,B_succ,U_succ]
    linarith only [s,incidence₂ hb c (i+1)]

lemma total (b c : ℕ) : U b c (min b c) = c * ((b-1)+c).choose c := by
  have e : U b c (min b c) = U b c c := by
    apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right b c)))
    intro j hj nj
    simp only [mem_range] at hj nj
    have d : b-1 < j := by omega
    simp [u,Nat.choose_eq_zero_of_lt d]
  rw [e,U,Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [Nat.choose_symm (mem_range_succ_iff.mp hj)]
  unfold u
  ring

end FlagPacking
