import ProductFlags.Exact

/-! Threading a flag through prescribed objects of dyadic sizes. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

theorem thread {α : Type*} [Preorder α] (s : α → ℕ)
    (c : ℕ → α) (mc : Monotone c) (ec : ∀ k, s (c k) = 2^k)
    (zero : α) (emp : s zero = 0) (base : ∀ k, zero ≤ c k)
    (add : ∀ k X, X ≤ c k → s X < s (c k) →
       ∃ Y, X ≤ Y ∧ Y ≤ c k ∧ s Y = s X + 1) :
    ∃ A : ℕ → α, Monotone A ∧ (∀ n, s (A n) = n) ∧
      ∀ n k : ℕ, n ≤ 2^k → A n ≤ c k := by
  let T := fun n : ℕ => {X : α // s X = n ∧ ∀ k, n ≤ 2^k → X ≤ c k}
  have ext (n : ℕ) (X : T n) : ∃ Y : T (n+1), X.val ≤ Y.val := by
    have h : ∃ k : ℕ, n+1 ≤ 2^k := ⟨n,Nat.lt_pow_self (by decide : 1 < 2)⟩
    let j := Nat.find h
    have ej : n+1 ≤ 2^j := Nat.find_spec h
    obtain ⟨Y, h₁,h₂,h₃⟩ := add j X.val (X.property.2 _ (by omega))
      (by rw [ec,X.property.1]; exact ej)
    exact ⟨⟨Y,h₃.trans (by rw [X.property.1]),
      fun _ e => h₂.trans (mc (Nat.find_min' h e))⟩,h₁⟩
  let f : ∀ n, T n := Nat.rec (motive := T) ⟨zero, emp,fun k _ => base k⟩
    fun n X => Classical.choose (ext n X)
  exact ⟨fun n => (f n).val,
    monotone_nat_of_le_succ (fun n => Classical.choose_spec (ext n (f n))),
    fun n => (f n).property.1, fun n => (f n).property.2⟩

theorem forced {d : ℕ → ℕ} (h : Schedule d)
    (upper : ∀ n k : ℕ, n < 2^k → d n ≤ 2^k)
    (n : ℕ) (hn : 1 ≤ n) : d n = block n := by
  have ub := upper n (Nat.log 2 n+1) (block_band n hn).1
  refine le_antisymm ub ?_
  have aux (t j : ℕ) (e : t = 2^j) (et : t ≤ n) : 2*t ≤ d n := by
    have pt : 1 ≤ t := e.symm ▸ Nat.one_le_pow j 2 (by decide)
    have init : 2*t ≤ d t := by
      have h₁ := upper (t-1) j (by rw [← e]; omega)
      rw [← e] at h₁
      have h₂ := h.space t
      have hi : t-1+1 = t := by omega
      have := h.jump (t-1) (by rw [hi]; omega)
      rwa [hi] at this
    clear ub hn
    induction n, et using Nat.le_induction with
    | base => exact init
    | succ u hu ih =>
      by_cases eq : d u = d (u+1)
      · exact eq ▸ ih
      · exact le_trans (by omega : 2*t ≤ 2*(u+1)) (h.jump _ eq)
  unfold block
  rw [pow_succ,mul_comm]
  exact aux _ _ rfl (Nat.pow_log_le_self _ (by omega))

theorem agree {d : ℕ → ℕ} (h : ∀ n, 1 ≤ n → d n = block n)
    (Q : ℕ → ℕ → ℝ) (N : ℕ) : total Q d N = total Q block N := by
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_Ico.mp hi).1]

end ProductFlags
