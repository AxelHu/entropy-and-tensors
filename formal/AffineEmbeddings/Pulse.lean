import AffineEmbeddings.Bits

/-! A return in bounded time pays for all but at most one mark per group. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

def pulse (p : Prop) : ℝ := if p then 1 else 0

lemma pulse_nonneg (p : Prop) : 0 ≤ pulse p := by unfold pulse; split <;> norm_num

lemma pulse_mono {p q : Prop} (h : p → q) : pulse p ≤ pulse q := by
  by_cases hp : p
  · simp [pulse,hp,h hp]
  simpa only [pulse,hp,if_false] using pulse_nonneg q

lemma pulse_union {p q : Prop} : pulse (p ∨ q) ≤ pulse p + pulse q := by
  by_cases h : p <;> by_cases k : q <;> norm_num [pulse,h,k]

lemma pulse_resample {n T i : ℕ} (h : i+n ≤ T) (u : Bits n)
    (P : Bits T → Prop) (stable : ∀ ω (v : Bits n), P (edit ω i v) ↔ P ω) :
    av univ (fun ω => pulse (P ω)) / (2:ℝ)^n =
    av univ (fun ω => pulse (P ω ∧ block ω i n = u)) := by
  rw [resample h (fun ω => pulse (P ω ∧ block ω i n = u)),← av_div]
  apply av_congr
  intro ω _
  by_cases hw : P ω
  · simp [av,pulse,stable,hw,block_edit _ _ h]
  simp [av,pulse,stable,hw]

def again (N L : ℕ) (P : ℕ → Prop) (j : ℕ) : Prop :=
  P j ∧ ∃ k < N, j < k ∧ k ≤ j+L ∧ P k

lemma again_bound (N L : ℕ) (hL : 0 < L) (P : ℕ → Prop) :
    (∑ j ∈ range N, pulse (P j)) ≤ N/(L:ℝ)+1 + ∑ j ∈ range N, pulse (again N L P j) := by
  let lone (j : ℕ) := P j ∧ ¬again N L P j
  let s := (range N).filter lone
  have inj : Set.InjOn (fun j => j/L) s := by
    have cmp (j k : ℕ) (hj : j ∈ s) (hk : k ∈ s) (he : j/L = k/L) : k ≤ j := by
      by_contra! h
      have hd := Nat.lt_mul_div_succ k hL
      rw [← he,mul_add,mul_one,mul_comm L (j/L)] at hd
      have hl := Nat.div_mul_le_self j L
      obtain ⟨_,hp,hn⟩ := mem_filter.mp hj
      obtain ⟨hk,hq,_⟩ := mem_filter.mp hk
      exact hn ⟨hp,k,mem_range.mp hk,h,by omega,hq⟩
    exact fun j hj k hk h => Nat.le_antisymm (cmp _ _ hk hj h.symm) (cmp _ _ hj hk h)
  have b : #s ≤ N/L+1 := by
    rw [← card_range (N/L+1)]
    exact card_le_card_of_injOn _ (fun _ h => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp h).1).le))) inj
  have bs : (∑ j ∈ range N, pulse (lone j)) ≤ N/(L:ℝ)+1 := by
    apply le_trans _ (show (#s:ℝ) ≤ N/(L:ℝ)+1 from ?_)
    · apply le_of_eq
      calc
        _ = ∑ j ∈ range N, if lone j then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro j _
          by_cases hj : lone j <;> simp [pulse,hj]
        _ = (#s : ℝ) := sum_boole lone _
    exact (show (#s : ℝ) ≤ (N/L : ℕ)+ (1:ℝ) by exact_mod_cast b).trans
      (add_le_add_left Nat.cast_div_le _)
  apply le_trans _ (add_le_add_left bs _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  exact (pulse_mono (q:=lone j ∨ again N L P j)
    (fun h => by by_cases hr : again N L P j; exact .inr hr; exact .inl ⟨h,hr⟩)).trans pulse_union

end AffineEmbeddings
