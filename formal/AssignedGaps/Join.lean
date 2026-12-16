import AssignedGaps.Tail
import AssignedGaps.Head

/-! Joining a dense initial segment and a sparse tail; quantitative bounds. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open scoped Classical

def Separated (S : ℕ → Times) (q : ℕ → ℤ) : Prop :=
  ∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, x ≠ y ∧ 2 ≤ |(x-q i)-(y-q j)|

def cut (r : ℕ → ℝ) (J i : ℕ) := if i < J then 0 else r i

def quota (r : ℕ → ℝ) (β C : ℝ) (S : ℕ → Times) (K : ℕ → ℝ) : Prop :=
   (∀ j, Fits (S j) (r j) (K j)) ∧
   ∀ a b : ℤ, a ≤ b → count (times₁ S) a b ≤ β*(b-(a:ℝ))+C

def splice (H T : ℕ → Times) (J i : ℕ) : Times := if i < J then H i else T i

theorem joint_cover (H T : ℕ → Times) (J : ℕ) (a b : ℤ) :
    count (times₁ (splice H T J)) a b ≤
         (∑ i ∈ range J, count (H i) a b) + count (times₁ T) a b := by
  unfold count
  rw [sum_comm (s:=range J),←sum_add_distrib]
  apply sum_le_sum;intro t _
  have hn := sum_nonneg (s:=range J) (fun i _ => hit_nn (H i) t)
  by_cases ht : t ∈ times₁ (splice H T J)
  · rw [hit_yes ht]
    obtain ⟨i,hi⟩ := ht
    unfold splice at hi
    by_cases hh : i < J
    · rw [if_pos hh] at hi
      have he := single_le_sum (f:=fun i => hit (H i) t)
        (fun j _ => hit_nn (H j) t) (mem_range.mpr hh)
      exact le_trans ((hit_yes hi).symm.le.trans he) (le_add_of_nonneg_right (hit_nn _ _))
    · rw [if_neg hh] at hi
      rw [hit_yes (show t ∈ times₁ T from ⟨i,hi⟩)]
      exact le_add_of_nonneg_left hn
  · rw [hit_no ht];exact add_nonneg hn (hit_nn _ _)

theorem combine {r : ℕ → ℝ} {β : ℝ} {R : ℤ} {J : ℕ}
    (hr : ∀ i, 0 ≤ r i) (hR : 4 < R)
    (hs : (∑ i ∈ range J, r i) * R < (R:ℝ)-4)
    (hb : (∑ i ∈ range J,r i)+1/(R:ℝ) ≤ β)
    (ht : ∀ n : ℕ, (∑ i ∈ range n, cut r J i)*(20*R) ≤ 1) :
    ∃ (C : ℝ) (K : ℕ → ℝ), ∀ q : ℕ → ℤ, ∃ S : ℕ → Times,
       Separated S q ∧ quota r β C S K := by
  obtain ⟨C,_,hf⟩ := head hR hr hs
  refine ⟨J*C+1,fun j => if j < J then C else budget j,?_⟩
  intro q
  have hRp : 0 < R := by omega
  have hn (i) : 0 ≤ cut r J i := by unfold cut;split;exact le_rfl;apply hr
  obtain ⟨T,hT,hsep⟩ := reserve_tail hRp hn ht q
  obtain ⟨H,hH,h1,h2⟩ := hf q _ _ hsep.first hsep.second
  refine ⟨splice H T J,?_,?_,?_⟩
  · intro i j hij x hx y hy
    unfold splice at hx hy
    by_cases hj : j < J
    · rw [if_pos hj] at hy
      rw [if_pos (by omega : i < J)] at hx
      obtain ⟨h₁,h₂⟩ := h1 i j hij hj _ hx _ hy
      exact ⟨by rintro rfl;simp at h₁,h₂⟩
    rw [if_neg hj] at hy
    by_cases hi : i < J
    · rw [if_pos hi] at hx
      obtain ⟨h₁,h₂⟩ := h2 i hi x hx
      exact ⟨by rintro rfl;exact h₁ ⟨j,hy⟩,h₂ _ ⟨j,slide (q j) hy⟩⟩
    rw [if_neg hi] at hx
    obtain ⟨h₁,h₂⟩ := hsep i j _ hx _ hy (.inl (ne_of_lt hij))
    exact ⟨by rintro rfl;simp at h₁;omega,le_trans (by omega : 2 ≤ R) h₂⟩
  · intro j
    by_cases hj : j < J
    · simpa only [splice,if_pos hj] using hH j hj
    · simpa only [splice,cut,if_neg hj] using hT j
  · intro a b hab
    have h₁ : (∑ i ∈ range J, count (H i) a b) ≤
          (∑ i ∈ range J, r i)*(b-(a:ℝ))+J*C := by
      calc ∑ i ∈ range J, count (H i) a b
         _ ≤ ∑ i ∈ range J, (r i*(b-(a:ℝ))+C) :=
           sum_le_sum (fun i hi => (hH i (mem_range.mp hi)).upper hab)
         _ = _ := by rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_mul]
    have h₂ := Spaced.global hRp hsep.first hab
    have ha : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
    refine (joint_cover H T J a b).trans ?_
    have hh := mul_le_mul_of_nonneg_right hb ha
    simp only [div_eq_mul_inv] at hh h₂
    linarith
end

end AssignedGaps
