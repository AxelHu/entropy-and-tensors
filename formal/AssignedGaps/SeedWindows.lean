import AssignedGaps.Seeds
import AssignedGaps.Harvest

/-! A seed yields enough admissible positions; disjoint arcs keep their two clock images separate. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section

theorem multiples {p : ℕ} {E : Times} {r : ℝ}
    (hs : ∀ x : ℤ, r*p ≤ count E x (x+p)) (x : ℤ) (n : ℕ) :
    r*(p*n) ≤ count E x (x+p*(n:ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := hs (x+p*(n:ℤ))
    have h₁ : x ≤ x+p*(n:ℤ) := le_add_of_nonneg_right (by positivity)
    have h₂ : x+p*(n:ℤ) ≤ x+p*(n:ℤ)+p := le_add_of_nonneg_right (by positivity)
    have ht := add_le_add ih hh
    rw [cnt_add E h₁ h₂] at ht
    rw [Nat.cast_succ,Nat.cast_succ]
    rw [show x+(p:ℤ)*((n:ℤ)+1) = x+p*(n:ℤ)+p by ring]
    linarith

theorem all_windows {p : ℕ} {E : Times} {r : ℝ}
    (hp : 0 < p) (hr : 0 ≤ r) (hu : r ≤ 1) (hs : ∀ x : ℤ, r*p ≤ count E x (x+p))
    (x y : ℤ) (hxy : x ≤ y) :
    r*(y-(x:ℝ))-p ≤ count E x y := by
  have hpp : (0:ℤ) < p := by exact_mod_cast hp
  let n := ((y-x)/(p:ℤ)).toNat
  have hn : (n:ℤ) = (y-x)/(p:ℤ) := Int.toNat_of_nonneg
     (Int.ediv_nonneg (by omega) hpp.le)
  have h₁ : x+(p:ℤ)*n ≤ y := by
    rw [hn];have := Int.emod_add_mul_ediv (y-x) p
    have := Int.emod_nonneg (y-x) hpp.ne';omega
  have h₂ : (y:ℝ)-x ≤ p*(n:ℝ)+p := by
    suffices y-x ≤ (p:ℤ)*n+p by exact_mod_cast this
    rw [hn];have := Int.emod_add_mul_ediv (y-x) p
    have := Int.emod_lt_of_pos (y-x) hpp;omega
  refine le_trans ?_ ((multiples hs x n).trans (cnt_sub le_rfl h₁))
  linarith [mul_le_mul_of_nonneg_left h₂ hr,mul_le_mul_of_nonneg_right hu
             (Nat.cast_nonneg (α:=ℝ) p)]

def inArc (α s w ζ : ℝ) (x : ℤ) : Prop :=
  ∃ z : ℤ, s-ζ ≤ α*x-z ∧ α*x-z ≤ s+w+ζ

theorem separated_arcs {α s w s' w' ζ : ℝ} {x y : ℤ}
    (hα : 0 < α) (hα' : α < ζ)
    (hl : 0 ≤ s) (hm : s+w+5*ζ ≤ s') (hu : s'+w'+5*ζ ≤ 1)
    (h : inArc α s w ζ x) (h' : inArc α s' w' ζ y) : 2 ≤ |x-y| := by
  obtain ⟨u,hu₁,hu₂⟩ := h
  obtain ⟨v,hv₁,hv₂⟩ := h'
  apply le_of_not_gt;intro hc
  have hd : |(x:ℝ)-y| < 2 := by exact_mod_cast hc
  obtain ⟨hd₁,hd₂⟩ := abs_lt.mp hd
  rcases lt_or_ge v u with hv|hv
  · have hv' : (v:ℝ)+1 ≤ u := by exact_mod_cast (show v+1 ≤ u by omega)
    linarith [mul_lt_mul_of_pos_left hd₂ hα]
  · have hv' : (u:ℝ) ≤ v := by exact_mod_cast hv
    linarith [mul_lt_mul_of_pos_left hd₁ hα]

theorem field_arc {α s w ζ : ℝ} {x R q : ℤ} {T U : Times}
    (hα : 0 < α) (hα' : α*(R+1) < ζ) (hR : 0 < R)
    (hq : ∃ n : ℤ, |α*q-n| < α+ζ-α*R)
    (h : x ∈ field (seeds α s w) T U R q) :
    inArc α s w ζ x ∧ inArc α s w ζ (x-q) := by
  obtain ⟨⟨t,⟨k,hk,hk'⟩,ht,ht'⟩,_⟩ := h
  obtain ⟨n,hn⟩ := hq
  have hl : (t:ℝ) ≤ x := by exact_mod_cast ht
  have hu : (x:ℝ)+1 ≤ t+R := by exact_mod_cast (show x+1 ≤ t+R by omega)
  have h₁ := mul_le_mul_of_nonneg_left hl hα.le
  have h₂ := mul_le_mul_of_nonneg_left hu hα.le
  have h₃ : α ≤ α*R := le_mul_of_one_le_right hα.le
     (by exact_mod_cast (show 1 ≤ R by omega))
  obtain ⟨ha,hb⟩ := abs_lt.mp hn
  constructor
  · exact ⟨k,by linarith,by linarith⟩
  · refine ⟨k-n,?_⟩;push_cast;constructor <;> linarith
end

end AssignedGaps
