import ExteriorSieve.FiniteBound
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
namespace ExteriorSieve

variable {n r m h c g q T u L k : ℕ}


/-- Loss in digits per unit r. Not optimized. -/
def debit (h m : ℕ) := (14 + 2^h + m)*(h+3)^2

structure Regime (q n r m h c : ℕ) : Prop where
  prime : 2 ≤ q
  positive : 0 < m
  large : h+3 < r
  resonant : m * r.choose (h+3) = r*c
  ambient : n = r+c
  low : r*r ≤ 64*n
  tall : 128*r ≤ n
  exp : n+1 ≤ q^r
  gap : debit h m * r + r ≤ n
  size : 4096 ≤ n

lemma forfeit (hr : 1 ≤ r) :
    (6*r+4*r+(h+2))*(h+2) ≤ debit h m*r ∧
    r*(2^h*(h+2))+(2^h*(h+2))*r*(h+2) ≤ debit h m*r ∧
    r + 2*r*(h+3) + m ≤ debit h m*r ∧
    2*r + (h+2)*r ≤ debit h m*r := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold debit
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> omega

def target (h n r m : ℕ) := (h+2)*n - debit h m*r

lemma coverage (s : Regime q n r m h c) :
    r ≤ target h n r m ∧ target h n r m + debit h m*r = (h+2)*n := by
  have l : debit h m * r + r ≤ (h+2)*n := s.gap.trans (Nat.le_mul_of_pos_left _ (by omega))
  unfold target
  omega

lemma resonate (s : Regime q n r m h c) : Resonance n r m h c (target h n r m) := by
  have a := s.ambient
  have b := (coverage s).2
  obtain ⟨_,_,z,y⟩ := forfeit (h := h) (m := m) (r := r) (by have := s.large; omega)
  refine ⟨s.positive,s.ambient,s.large,s.resonant,?_,?_⟩
  · linarith only [z,b,Nat.zero_le n,Nat.zero_le ((h+3)^2)]
  · rw [a] at b ⊢
    linarith

lemma cut_window (s : Regime q n r m h c) :
    Window q n r h (n/4096) r (n/4) (target h n r m) := by
  have a := s.size
  have b := s.tall
  have l := s.large
  have ex := s.exp
  have z := (coverage s).2
  obtain ⟨x,y,_⟩ := forfeit (h := h) (m := m) (r := r) (by omega)
  refine ⟨by omega,by omega,by omega,by omega,ex,by omega,?_,by omega⟩
  have e₁ := Nat.mul_le_mul (s.low) (show 4096 * (n/4096) ≤ n by omega)
  have e₂ := Nat.mul_le_mul (show 2*(r+n/4) ≤ 3*(n/4) by omega)
    (show n/4 ≤ n/4 by omega)
  have e₃ := Nat.mul_le_mul_right (n/4) (show 4*(n/4) ≤ n by omega)
  have e₄ := Nat.mul_le_mul_right n (show 5*(n/4) ≥ n by omega)
  have e₅ := Nat.mul_le_mul_right n (show 128*(h+2) ≤ n by omega)
  linarith only [e₁,e₂,e₃,e₄,e₅,z,Nat.zero_le (debit h m*r)]

end ExteriorSieve
end
