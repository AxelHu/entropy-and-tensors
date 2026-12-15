import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace ExteriorSieve
open Function
open scoped Classical


lemma ends (f : ℕ → ℤ) {l d r : ℕ} {x : ℤ}
    (con : ∀ i ≥ l, f i + f (i+2) ≤ 2*f (i+1))
    (lo : x ≤ f l) (hi : x ≤ f r) (a : l ≤ d) (b : d ≤ r) : x ≤ f d := by
  induction d, a using Nat.le_induction with
  | base => exact lo
  | @succ d hd ih =>
    by_contra! bad
    have prev := ih (by omega)
    have step : ∀ j ≥ d, f (j+1) < x ∧ f (j+1) < f j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => omega
      | @succ j hj ih =>
        have h := con j (by omega)
        change f (j+2) < x ∧ f (j+2) < f (j+1)
        omega
    have q := step (r-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at q
    omega

def costAt (n r m k d : ℕ) : ℤ :=
  (d:ℤ)*(n+d-2*r) - m*(d.choose k : ℤ)

variable {n r m h d c g : ℕ}

lemma concave_cost (hm : 0 < m) (hd : h+3 ≤ d) :
    costAt n r m (h+3) d + costAt n r m (h+3) (d+2) ≤
    2*costAt n r m (h+3) (d+1) := by
  have e : 2 ≤ m * d.choose (h+1) := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
    have z := Nat.choose_le_choose (h+1) (by omega : h+2 ≤ d)
    rw [Nat.choose_succ_self_right] at z
    omega
  have h₁ : (2:ℤ) ≤ (m:ℤ) * (d.choose (h+1) : ℤ) := by exact_mod_cast e
  unfold costAt
  rw [Nat.choose_succ_succ (d+1) (h+2), Nat.choose_succ_succ d (h+2),
    Nat.choose_succ_succ d (h+1)]
  push_cast
  linarith

structure Resonance (n r m h c g : ℕ) : Prop where
  positive : 0 < m
  ambient : n = r+c
  large : h+3 < r
  resonant : m * r.choose (h+3) = r*c
  lo : g + r + 2*r*(h+3) + m ≤ (h+3)*(n+(h+3))
  hi : g + 2*r ≤ (h+2)*c + 1

lemma cost_end (s : Resonance n r m h c g) :
    (g:ℤ) + r ≤ costAt n r m (h+3) (r-1) := by
  rcases s with ⟨_,rfl,rh,res,_,hi⟩
  cases r with
  | zero => omega
  | succ r =>
    have k : m * r.choose (h+2) = (h+3)*c := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r)
      calc
        _ = m * ((r+1)*r.choose (h+2)) := by rw [mul_left_comm]
        _ = _ := by rw [Nat.add_one_mul_choose_eq, ←mul_assoc,res];simp only [Nat.succ_eq_add_one];ring
    rw [Nat.choose_succ_succ,mul_add,k] at res
    unfold costAt
    simp only [Nat.succ_sub_one]
    have l : (g:ℤ)+2*(r+1) ≤ (h+2 : ℤ) * c+1 := by exact_mod_cast hi
    have y : (h+3 : ℤ)*c + m * (r.choose (h+3) : ℤ) = (r+1 : ℤ)*c := by
      exact_mod_cast res
    push_cast
    linarith

lemma cost_all (s : Resonance n r m h c g) (hd : h+3 ≤ d) (hr : d < r) :
    (g:ℤ) + r ≤ costAt n r m (h+3) d := by
  refine ends (costAt n r m (h+3)) (fun _ h => concave_cost s.positive h) ?_
    (cost_end s) hd (by omega)
  unfold costAt
  have z : (g:ℤ) + r + 2*r*(h+3) + m ≤ (h+3 : ℤ)*(n+(h+3)) := by exact_mod_cast s.lo
  rw [Nat.choose_self]
  push_cast
  linarith

lemma shell_cost_gap (s : Resonance n r m h c g) (hd : h+3 ≤ d) (hr : d < r) :
    (g + d.choose (h+3)*m) + ((n-d)*(r-d)+(r-d)+(r*d+d)) ≤
    (r.choose (h+3)*m) + ((r-d)*(r-d)+d*d) := by
  have hn : d ≤ n := by rw [s.ambient];omega
  have h₁ := cost_all s hd hr
  unfold costAt at h₁
  have h₂ : ((r.choose (h+3) : ℕ) : ℤ) * m = (r:ℤ) * (n-r : ℤ) := by
    have h : r.choose (h+3) * m = r*c := by rw [mul_comm];exact s.resonant
    rw [s.ambient,Nat.cast_add,add_sub_cancel_left]
    exact_mod_cast h
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add,Nat.cast_sub hn,Nat.cast_sub hr.le,Nat.cast_mul]
  linarith

end ExteriorSieve
end
