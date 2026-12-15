import WeakEmbeddings.Boundary

/-! A finite recurrence estimate for marks that must be a full block apart. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings


lemma spaced_mod {x y n : ℕ} (h : x < y) (he : x % n = y % n) : x+n ≤ y := by
  have hy := Nat.mod_add_div y n
  rw [← he] at hy
  have hx := Nat.mod_add_div x n
  have hs : n * (x/n) < n * (y/n) := by omega
  have hd := Nat.mul_le_mul_left n (Nat.lt_of_mul_lt_mul_left hs)
  rw [Nat.mul_succ] at hd
  omega

def Distant (N n L : ℕ) (P : ℕ → Prop) (j : ℕ) :=
  P j ∧ ∃ k < N, j+n ≤ k ∧ k ≤ j+L ∧ P k

lemma distant_bound (N n L : ℕ) (hL : 0 < L) (P : ℕ → Prop) :
    (∑ j ∈ range N, pulse (P j)) ≤ (N/(L:ℝ)+1)*(n+1:ℕ) +
       ∑ j ∈ range N, pulse (Distant N n L P j) := by
  let lone (j : ℕ) := P j ∧ ¬Distant N n L P j
  let s := (range N).filter lone
  have inj : Set.InjOn (fun j => (j/L,j%(n+1))) s := by
    have cmp (j k : ℕ) (hj : j ∈ s) (hk : k ∈ s)
        (he : (j/L,j%(n+1)) = (k/L,k%(n+1))) : k ≤ j := by
      by_contra! h
      obtain ⟨he,he'⟩ := Prod.mk.inj he
      have hd := Nat.lt_mul_div_succ k hL
      rw [← he,mul_add,mul_one,mul_comm L (j/L)] at hd
      have hl := Nat.div_mul_le_self j L
      obtain ⟨_,hp,hn⟩ := mem_filter.mp hj
      obtain ⟨hk,hq,_⟩ := mem_filter.mp hk
      exact hn ⟨hp,k,mem_range.mp hk,by have := spaced_mod h he';omega,by omega,hq⟩
    exact fun j hj k hk h => Nat.le_antisymm (cmp _ _ hk hj h.symm) (cmp _ _ hj hk h)
  have b : #s ≤ (N/L+1)*(n+1) := by
    have hb : #s ≤ #(range (N/L+1) ×ˢ range (n+1)) := by
      exact card_le_card_of_injOn _ (fun j h => mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp h).1).le)),
          mem_range.mpr (Nat.mod_lt j (by omega))⟩) inj
    simpa using hb
  have bs : (∑ j ∈ range N, pulse (lone j)) ≤ (N/(L:ℝ)+1)*(n+1:ℕ) := by
    apply le_trans _ (show (#s:ℝ) ≤ _ from ?_)
    · apply le_of_eq
      calc
        _ = ∑ j ∈ range N, if lone j then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro j _
          by_cases hj : lone j <;> simp [pulse,hj]
        _ = (#s : ℝ) := sum_boole lone _
    exact (show (#s : ℝ) ≤ ((N/L : ℕ)+ (1:ℝ))*(n+1:ℕ) by exact_mod_cast b).trans
      (mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _) (by positivity))
  apply le_trans _ (add_le_add_left bs _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  exact (pulse_mono (q:=lone j ∨ Distant N n L P j)
    (fun h => by by_cases hr : Distant N n L P j; exact .inr hr; exact .inl ⟨h,hr⟩)).trans pulse_union

end WeakEmbeddings
