import AssignedGaps.Phase

/-! Mixed-radix controls: room is reserved for both free address digits and steering blocks. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open scoped Classical

structure Slot where
  radix : ℕ
  active : Bool
  bias : ℝ
  step : ℝ
  symbol : ℕ
  positive : 0 < radix
  valid : if active then 2 ≤ |step| * radix else symbol < radix

def purpose (S : Slot) (p d : ℕ) : Prop :=
  d < S.radix ∧ if S.active then
     ∃ z : ℤ, ∀ y : ℝ, |y| ≤ 1 →
       |S.bias + S.step*((p*S.radix+d:ℕ)+y)-z| ≤ 2*|S.step|
  else d = S.symbol

theorem available (S : Slot) (p : ℕ) : ∃ d, purpose S p d := by
  have h := S.valid
  by_cases hx : S.active
  · rw [if_pos hx] at h
    obtain ⟨d,hd,z,hz⟩ := phase_window h (S.bias+S.step*(p*S.radix:ℕ))
    refine ⟨d,hd,?_⟩
    rw [if_pos hx]
    refine ⟨z,fun y hy => ?_⟩
    rw [Nat.cast_add,add_assoc (↑(p*S.radix:ℕ):ℝ),mul_add S.step (↑(p*S.radix:ℕ):ℝ),←add_assoc]
    exact hz y hy
  · rw [if_neg hx] at h
    exact ⟨S.symbol,h,by rw [if_neg hx]⟩

def digit (S : Slot) (p : ℕ) := (available S p).choose

def width (D : ℕ → Slot) : ℕ → ℕ
  | 0 => 1
  | n+1 => width D n * (D n).radix

def word (D : ℕ → Slot) : ℕ → ℕ
  | 0 => 0
  | n+1 => word D n * (D n).radix + digit (D n) (word D n)

theorem prefix_causal (D E : ℕ → Slot) (n : ℕ) (he : ∀ i < n, D i = E i) :
    word D n = word E n ∧ width D n = width E n := by
  induction n with
  | zero => simp [word,width]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i hi => he i (by omega))
    rw [word,word,width,width,he n (by omega),a,b];simp

theorem address (D : ℕ → Slot) (n : ℕ) (h : (D n).active = false) :
    word D (n+1) = word D n * (D n).radix + (D n).symbol := by
  have hd : purpose (D n) (word D n) (digit (D n) (word D n)) := (available _ _).choose_spec
  have he := hd.2
  simp only [h,Bool.false_eq_true,↓reduceIte] at he
  rw [word,he]

theorem width_pos (D : ℕ → Slot) (n : ℕ) : 0 < width D n := by
  induction n with
  | zero => simp [width]
  | succ n ih => rw [width];exact mul_pos ih (D n).positive

theorem prefix_bound (D : ℕ → Slot) (x : ℝ) (n : ℕ)
    (hlo : word D n ≤ (width D n:ℝ)*x) (hhi : (width D n:ℝ)*x < word D n+1) :
    ∀ i ≤ n, word D i ≤ (width D i:ℝ)*x ∧ (width D i:ℝ)*x < word D i+1 := by
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i;exact ⟨hlo,hhi⟩
  | succ n ih =>
    intro i hi
    rcases eq_or_lt_of_le hi with he | h
    · subst i;exact ⟨hlo,hhi⟩
    apply ih _ _ i (by omega)
    · rw [word,width] at hlo;push_cast at hlo
      apply (mul_le_mul_iff_right₀ (by exact_mod_cast (D n).positive : 0 < ((D n).radix:ℝ))).mp
      linarith [Nat.cast_nonneg (α:=ℝ) (digit (D n) (word D n))]
    · rw [word,width] at hhi;push_cast at hhi
      have h₀ : digit (D n) (word D n) < (D n).radix := (available _ _).choose_spec.1
      have h₁ : (digit (D n) (word D n):ℝ)+1 ≤ (D n).radix := by
        exact_mod_cast (show digit (D n) (word D n) + 1 ≤ (D n).radix by omega)
      apply (mul_lt_mul_iff_right₀ (by exact_mod_cast (D n).positive : 0 < ((D n).radix:ℝ))).mp
      linarith
end

end AssignedGaps
