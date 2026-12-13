import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace QuadraticTPP

lemma price {m r n b g t j : ℕ} (hr : 0 < r)
    (d : m*r ≤ n^2) (j0 : j ≤ b) (w : m^2 ≤ j*r^2) (u : t ≤ b*m) (hg : g = b*n) :
    t ≤ g*n ∧ t^4 ≤ g^4*j ∧ t^5 ≤ g^6 := by
  have a : t ≤ g*n := by
    calc
      _ ≤ b*m := u
      _ ≤ b*(m*r) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hr)
      _ ≤ b*n^2 := Nat.mul_le_mul_left _ d
      _ = _ := by rw [hg]; ring
  have k : t^4 ≤ g^4*j := by
    calc
      _ ≤ (b*m)^4 := by gcongr
      _ = (b^4*m^2)*m^2 := by ring
      _ ≤ (b^4*m^2)*(j*r^2) := Nat.mul_le_mul_left _ w
      _ = b^4*j*(m*r)^2 := by ring
      _ ≤ b^4*j*(n^2)^2 := by gcongr
      _ = _ := by rw [hg]; ring
  exact ⟨a,k,by
    rw [pow_succ]
    exact (Nat.mul_le_mul (k.trans (Nat.mul_le_mul_left _ j0)) a).trans_eq (by rw [hg]; ring)⟩

end QuadraticTPP
