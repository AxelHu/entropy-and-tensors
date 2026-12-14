import FlagPacking.Model
import FlagPacking.Depth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A comparison principle for the two cumulative transport inequalities. -/
namespace FlagPacking
open Fintype (card)
variable {G : Type*} [Fintype G] {a b c r : ℕ} {p q : G → ℕ}

/-- The comparison is independent of the group operation. -/
structure System (a b c : ℕ) (p q : G → ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  initial : c ≤ count a p 0
  first (i : ℕ) (hi : i ≤ c) :
    b*(a*(c-i)*count a p i + depth a p i) + c*depth a q (i+1) ≤
      c*a*(i+1)*count a q (i+1)
  second (i : ℕ) (hi : i ≤ b) :
    c*(a*(b-i)*count a q i + depth a q i) + b*depth a p i ≤
      b*a*i*count a p i

private lemma row {u v l m x y d e t j : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hj : 0 < j)
    (model : b*(t*u + l) + c*m = c*j*v)
    (data : b*(a*t*x + d) + c*e ≤ c*a*j*y)
    (h₁ : u ≤ x) (h₂ : a*l ≤ d) (h₃ : a*m ≤ e) :
    v ≤ y ∧ (y ≤ v → a*l = d ∧ a*m = e) := by
  have k : b*(a*t*u + a*l) + c*(a*m) = c*a*j*v := by
    linarith only [congrArg (fun z => a*z) model]
  have h₄ : b*(a*t*u) ≤ b*(a*t*x) := by gcongr
  have h₅ := Nat.mul_le_mul_left b h₂
  have h₆ := Nat.mul_le_mul_left c h₃
  constructor
  · exact Nat.le_of_mul_le_mul_left (by linarith only [k,h₄,h₅,h₆,data])
      (show 0 < c*a*j by positivity)
  intro h
  have h₇ := Nat.mul_le_mul_left (c*a*j) h
  exact ⟨Nat.eq_of_mul_eq_mul_left hb (by linarith only [k,h₄,h₅,h₆,h₇,data]),
    Nat.eq_of_mul_eq_mul_left hc (by linarith only [k,h₄,h₅,h₆,h₇,data])⟩

private lemma scale {u v l m t j : ℕ} (d : ℕ)
    (base : b*(t*u + l) + c*m = c*j*v) :
    b*(t*(d*u) + d*l) + c*(d*m) = c*j*(d*v) := by
  linarith only [congrArg (fun z => d*z) base]

private lemma scale_le {x y l m t j : ℕ} (w : ℕ)
    (base : b*(a*t*x + l) + c*m ≤ c*a*j*y) :
    b*(a*t*(w*x) + w*l) + c*(w*m) ≤ c*a*j*(w*y) := by
  linarith only [Nat.mul_le_mul_left w base]

variable {d w : ℕ}

structure Dominates (a b c d w : ℕ) (p q : G → ℕ) (i : ℕ) : Prop where
  m : d*U b c i ≤ w*count a p i
  n : d*V b c i ≤ w*count a q i
  l : a*(d*A b c i) ≤ w*depth a p i
  e : a*(d*B b c i) ≤ w*depth a q i

lemma System.dominates (s : System a b c p q) (v₀ : d*c ≤ w*count a p 0)
    (i : ℕ) (hi : i ≤ min b c) : Dominates a b c d w p q i := by
  induction i with
  | zero =>
    constructor
    · simpa using v₀
    all_goals simp
  | succ i ih =>
    have h := ih (by omega)
    have d' : a*(d*A b c (i+1)) ≤ w*depth a p (i+1) := by
      rw [A_succ]
      linarith only [h.l,Nat.mul_le_mul_left a h.m,Nat.mul_le_mul_left w (depth_step a i p)]
    have e : a*(d*B b c (i+1)) ≤ w*depth a q (i+1) := by
      rw [B_succ]
      linarith only [h.e,Nat.mul_le_mul_left a h.n,Nat.mul_le_mul_left w (depth_step a i q)]
    have n := (row s.ha s.hb s.hc (Nat.succ_pos i)
      (scale d (model₁ s.hb (by omega : i ≤ c)))
      (scale_le w (s.first i (by omega))) h.m h.l e).1
    have m := (row s.ha s.hc s.hb (Nat.succ_pos i)
      (scale d (model₂ s.hb (by omega : i+1 ≤ b) c))
      (scale_le w (s.second (i+1) (by omega))) n e d').1
    exact ⟨m,n,d',e⟩

lemma System.mass (s : System a b c p q) (v₀ : d*c ≤ w*count a p 0) :
    d*(c * ((b-1)+c).choose c) ≤ w*card G := by
  rw [← total]
  exact (s.dominates v₀ _ le_rfl).m.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))

lemma System.volume (s : System a b c p q) :
    c * ((b-1)+c).choose c ≤ card G := by
  simpa only [one_mul] using s.mass (show 1*c ≤ 1*count a p 0 by simpa using s.initial)

lemma System.orbit (s : System a b c p q) :
    count a p 0 * ((b-1)+c).choose c ≤ card G := by
  have t := s.mass (le_of_eq (Nat.mul_comm (count a p 0) c))
  rw [← mul_assoc, Nat.mul_comm _ c, mul_assoc] at t
  exact Nat.le_of_mul_le_mul_left t s.hc

lemma System.endpoints (s : System a b c p q) (v₀ : d*c ≤ w*count a p 0)
    (e : w*card G = d*(c * ((b-1)+c).choose c)) :
    a*(d*A b c (min b c)) = w*depth a p (min b c) ∧
    a*(d*B b c (min b c)) = w*depth a q (min b c) := by
  have h := s.dominates v₀ _ le_rfl
  have he : w*count a p (min b c) ≤ d*U b c (min b c) := by
    rw [total,← e]
    exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)
  have r : 0 < min b c := lt_min s.hb s.hc
  exact ((row s.ha s.hc s.hb r (scale d (model₂ s.hb (min_le_left b c) c))
    (scale_le w (s.second _ (min_le_left b c))) h.n h.e h.l).2 he).symm

end FlagPacking
