import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contiguous digit intervals, exact suffix reading, and the denominator
of the generating function in Section 6. -/
namespace DelaySpectrum

def width (B H m : ℕ) : ℕ → ℕ
  | 0 => m
  | r+1 => B*width B H m r + (H-1)

theorem append_digit (B H m x : ℕ) (hb : 0 < B) (hm : 0 < m) :
    x < B*m + (H-1) ↔
      ∃ y < m, ∃ z < B + (H-1), x = B*y+z := by
  constructor
  · intro hx
    by_cases h : x/B < m
    · exact ⟨x/B,h,x%B,by have := Nat.mod_lt x hb; omega,(Nat.div_add_mod x B).symm⟩
    · have hl : B*m ≤ x := by rw [Nat.mul_comm];exact Nat.mul_le_of_le_div B m x (by omega)
      have eq : B*(m-1)+B = B*m := by
        rw [← Nat.mul_succ,show (m-1).succ = m by omega]
      exact ⟨m-1,by omega,x-B*(m-1),by omega,by omega⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    have hy' := Nat.mul_le_mul_left B (show y+1 ≤ m by omega)
    rw [Nat.mul_succ] at hy'
    omega

theorem suffix_bound {B H : ℕ} (hb : H ≤ B) (hp : 1 ≤ H)
    (hs : H^2 < B) (r : ℕ) : width B H (H^2) r < B^(r+1) := by
  induction r with
  | zero => simpa [width] using hs
  | succ r ih =>
    have hk := Nat.mul_le_mul_left B (show width B H (H^2) r + 1 ≤ B^(r+1) from ih)
    rw [Nat.mul_succ] at hk
    rw [width,pow_succ B (r+1),Nat.mul_comm (B^(r+1))]
    omega

theorem recover_suffix {B H r s t i j : ℕ} (hb : H ≤ B) (hp : 1 ≤ H)
    (hs : H^2 < B)
    (hi : i < width B H (H^2) r) (hj : j < width B H (H^2) r)
    (he : B^(r+1)*s+i = B^(r+1)*t+j) : s = t ∧ i = j := by
  have hi' := hi.trans (suffix_bound hb hp hs r)
  have hj' := hj.trans (suffix_bound hb hp hs r)
  rcases lt_trichotomy s t with h | h | h
  · have hm := Nat.mul_le_mul_left (B^(r+1)) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    omega
  · subst t; omega
  · have hm := Nat.mul_le_mul_left (B^(r+1)) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    omega

theorem denominator (B H z : ℝ) :
    (1-B*H*z)*(1-H*z) - (B-1)*z*(H^2*(1-H*z)+(H-1)*H*z) =
    (1-(B*H+(B-1)*H^2)*z)*(1-H*z)-H*(H-1)*(B-1)*z^2 := by ring

end DelaySpectrum
