import ProductFlags.Schedule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each plateau begins at a jump; partial terminal plateaux are allowed. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

noncomputable section

def total (Q : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N, (Q (d n) (n+1) - Q (d n) n)

theorem by_runs {d : ℕ → ℕ} (h : Schedule d) (Q : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (base : F 1 = 0)
    (seg : ∀ a b D : ℕ, 1 ≤ a → a ≤ b → 2*a ≤ D → b ≤ D →
      Q D b - Q D a ≤ F b - F a)
    {N : ℕ} (hn : 1 ≤ N) : total Q d N ≤ F N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h₁ : N = 1
    · simp [h₁,total,base]
    let D := d (N-1)
    let P := fun a : ℕ => 1 ≤ a ∧ ∀ i ∈ Ico a N, d i = D
    have hp : ∃ a, P a := by
      refine ⟨N-1,by omega,?_⟩
      intro i hi
      obtain ⟨hi,hj⟩ := mem_Ico.mp hi
      rw [show i = N-1 by omega]
    classical
    let a := Nat.find hp
    obtain ⟨ha,eq⟩ := Nat.find_spec hp
    have han : a < N := by
      have : P (N-1) := by
        refine ⟨by omega,?_⟩
        intro i hi
        obtain ⟨hi,hj⟩ := mem_Ico.mp hi
        rw [show i = N-1 by omega]
      have he : a ≤ N-1 := Nat.find_min' hp this
      omega
    have hb : N ≤ D := (show N = (N-1)+1 by omega) ▸ h.space (N-1)
    have hd : 2*a ≤ D := by
      by_cases e : a = 1
      · omega
      have key : d (a-1) ≠ D := by
        intro hm
        have prev : P (a-1) := by
          refine ⟨by omega,?_⟩
          intro i hi
          obtain ⟨hi,hj⟩ := mem_Ico.mp hi
          by_cases ei : i = a-1
          · exact ei.symm ▸ hm
          · exact eq i (mem_Ico.mpr ⟨by omega,hj⟩)
        exact (show a-1 < a by omega).not_ge (Nat.find_min' hp prev)
      have ed := eq a (mem_Ico.mpr ⟨le_rfl,han⟩)
      have ep : a-1+1 = a := by omega
      have ej := h.jump (a-1) (by rw [ep,ed]; exact key)
      rwa [ep,ed] at ej
    have ih' := ih a han ha
    unfold total at ih' ⊢
    rw [← sum_Ico_consecutive _ ha han.le]
    have e₂ : ∑ n ∈ Ico a N, (Q (d n) (n+1) - Q (d n) n) = Q D N - Q D a := by
      refine (sum_congr rfl ?_).trans (sum_Ico_sub (Q D) han.le)
      intro i hi
      rw [eq i hi]
    rw [e₂]
    linarith [seg a N D ha han.le hd hb]

def block (n : ℕ) := 2 ^ (Nat.log 2 n + 1)

theorem block_band (n : ℕ) (hn : 0 < n) :
    n < block n ∧ block n ≤ 2*n := by
  refine ⟨Nat.lt_pow_succ_log_self (by norm_num) n,?_⟩
  unfold block
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 hn.ne'
  omega

theorem same_block {a b : ℕ} (h : a ≤ b) (e : b < block a) :
    Nat.log 2 b = Nat.log 2 a := by
  rcases a.eq_zero_or_pos with rfl|ha
  · have hb : b < 2 := by simpa [block] using e
    interval_cases b <;> simp
  exact Nat.log_eq_of_pow_le_of_lt_pow ((Nat.pow_log_le_self 2 ha.ne').trans h) e

theorem new_block {n : ℕ} (hn : 1 ≤ n) (e : ¬ n+1 < block n) :
    n+1 = block n ∧ Nat.log 2 (n+1) = Nat.log 2 n + 1 := by
  have := block_band n hn
  have hb : n+1 = block n := by omega
  exact ⟨hb, by rw [hb,block,Nat.log_pow (by norm_num)]⟩
end

end ProductFlags
