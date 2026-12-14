import GroupCompression.Pay

/-! Descending finite filtrations in a lattice, and addition of a two-step filtration. -/
noncomputable section
namespace GroupCompression
open Finset
variable {L : Type*} [Lattice L] {a z : L}

structure Scale (L : Type*) [Lattice L] where
  w : L → ℝ
  strict : StrictMono w
  modular : ∀ x y, w (x ⊔ y) + w (x ⊓ y) = w x + w y

structure Flag (z a : L) where
  f : ℕ → L
  h : ℕ
  start : f 0 = a
  anti : Antitone f
  tail (n : ℕ) : h < n → f n = z

namespace Flag
variable (F : Flag z a)

def init (hz : z ≤ a) : Flag z a where
  f n := if n = 0 then a else z
  h := 0
  start := rfl
  anti := antitone_nat_of_succ_le (by intro n; cases n <;> simp [hz])
  tail n hn := if_neg hn.ne'

lemma lo (n : ℕ) : z ≤ F.f n := by
  have hh := F.anti (show n ≤ F.h + n + 1 by omega)
  rw [F.tail _ (by omega)] at hh
  exact hh

lemma hi (n : ℕ) : F.f n ≤ a := (F.anti (Nat.zero_le n)).trans_eq F.start

include F in
lemma bounds : z ≤ a := (F.lo 0).trans (F.hi 0)

def add (x : L) : Flag z a where
  f n := match n with
    | 0 => F.f 0
    | m+1 => F.f (m+1) ⊔ (F.f m ⊓ x)
  h := F.h + 1
  start := F.start
  anti := antitone_nat_of_succ_le (by
    rintro (_|n)
    · exact sup_le (F.anti (by omega)) inf_le_left
    · exact (sup_le (F.anti (Nat.le_succ (n+1))) inf_le_left).trans le_sup_left)
  tail n hn := by
    cases n with
    | zero => omega
    | succ n =>
      dsimp
      rw [F.tail (n+1) (by omega), F.tail n (by omega),sup_eq_left.mpr inf_le_left]

@[simp] lemma step (x : L) (n : ℕ) : (F.add x).f (n+1) = F.f (n+1) ⊔ (F.f n ⊓ x) := rfl

lemma step_top (n : ℕ) : (F.add a).f (n+1) = F.f n := by
  rw [step, inf_eq_left.mpr (F.hi n),sup_eq_right.mpr (F.anti (Nat.le_succ _))]

lemma equiv (x : L) (n : ℕ) : F.f n ≤ (F.add x).f n := by
  cases n
  · exact le_rfl
  · exact le_sup_left

lemma lower (x : L) (n : ℕ) : F.f n ⊓ x ≤ (F.add x).f (n+1) := le_sup_right

def area (s : Scale L) (t : ℝ) : ℝ := ∑ j ∈ range F.h, t^j * (s.w (F.f (j+1)) - s.w z)

def charge (s : Scale L) (x : L) (t : ℝ) : ℝ :=
  t^F.h * (s.w x - s.w z) + (1-t) *
   ∑ j ∈ range F.h, t^j * (s.w x - s.w (F.f (j+1) ⊓ x))

lemma increment (s : Scale L) (t : ℝ) (x : L) (hx : z ≤ x) (hy : x ≤ a) :
    (F.add x).area s t = F.area s t + F.charge s x t := by
  let P := fun j : ℕ => s.w x - s.w (F.f j ⊓ x)
  have e (j : ℕ) : s.w ((F.add x).f (j+1)) - s.w z =
      s.w (F.f (j+1)) - s.w z + (P (j+1) - P j) := by
    have em := s.modular (F.f (j+1)) (F.f j ⊓ x)
    rw [← inf_assoc, inf_eq_left.mpr (F.anti (Nat.le_succ j))] at em
    rw [step]
    unfold P
    linarith
  have h (n : ℕ) : ∑ j ∈ range (n+1), t^j * (P (j+1) - P j) =
      t^n * P (n+1) + (1-t) * ∑ j ∈ range n, t^j * P (j+1) := by
    induction n with
    | zero => simp [P,F.start,inf_eq_right.mpr hy]
    | succ n ih =>
      rw [sum_range_succ,ih,sum_range_succ,pow_succ]
      ring
  have u : P (F.h + 1) = s.w x - s.w z := by
    unfold P
    rw [F.tail _ (Nat.lt_succ_self _),inf_eq_left.mpr hx]
  have hh : (F.add x).h = F.h + 1 := rfl
  unfold area
  rw [hh]
  simp_rw [e,mul_add,sum_add_distrib]
  rw [h,u, sum_range_succ, F.tail _ (Nat.lt_succ_self _),sub_self,mul_zero,add_zero]
  rfl

lemma charge_eq (s : Scale L) (t : ℝ) :
    F.charge s a t = s.w a - s.w z - (1-t) * F.area s t := by
  have g (n : ℕ) : t^n + (1-t) * ∑ j ∈ range n, t^j = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,sum_range_succ]; linarith
  have h (j : ℕ) : s.w a - s.w (F.f (j+1) ⊓ a) =
      (s.w a - s.w z) - (s.w (F.f (j+1)) - s.w z) := by
    rw [inf_eq_left.mpr (F.hi _)]
    ring
  unfold charge area
  simp_rw [h,mul_sub,sum_sub_distrib]
  simp only [← sum_mul]
  linear_combination (s.w a - s.w z) * g F.h

end Flag
end GroupCompression
