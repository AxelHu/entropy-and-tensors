import RareCylinders.Descent

/-! A lower envelope through repeated minimum operations in the separated example. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

/-- The extra last truncation is a bookkeeping device: it can only
decrease the claimed lower bound, so no map is required at that time. -/
theorem capped_step {m C k l x y x' y' : ℝ} (hm : 2 ≤ m) (hc : 0 ≤ C)
    (jump : 2*m*k ≤ l)
    (lo : m*(k+1)+m*min x (k-1)-C ≤ x')
    (hi : y' ≤ m*(k+1)+m*min y (k-1)+C) :
    m*(min x (k-2)-y-2*C) ≤ min x' (l-2) - y' - 2*C := by
  have hp : 0 ≤ m := by linarith
  have hmin : min x (k-2) ≤ min x (k-1) :=
    min_le_min le_rfl (by linarith)
  have hu : y' ≤ m*(k+1)+m*y+C := by
    linarith only [hi,mul_le_mul_of_nonneg_left (min_le_left y (k-1)) hp]
  have he := mul_le_mul_of_nonneg_right hm hc
  rw [le_sub_iff_add_le, le_sub_iff_add_le, le_min_iff]
  constructor
  · linarith only [lo,hu,he,mul_le_mul_of_nonneg_left hmin hp]
  · linarith only [jump,hu,he,hc,hm,mul_le_mul_of_nonneg_left (min_le_right x (k-2)) hp]

theorem amplification {m C gap : ℝ} {q : ℕ} (k x y : ℕ → ℝ)
    (hm : 2 ≤ m) (hc : 0 ≤ C) (hx : gap+2*C ≤ x 0 - y 0)
    (hk : gap+2*C ≤ k 0-2-y 0)
    (jump : ∀ i < q, 2*m*k i ≤ k (i+1))
    (lo : ∀ i < q, m*(k i+1)+m*min (x i) (k i-1)-C ≤ x (i+1))
    (hi : ∀ i < q, y (i+1) ≤ m*(k i+1)+m*min (y i) (k i-1)+C) :
    m^q * gap+2*C ≤ x q-y q := by
  have chain : ∀ i ≤ q, m^i * gap ≤ min (x i) (k i-2)-y i-2*C := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [pow_zero,one_mul,le_sub_iff_add_le,le_sub_iff_add_le, le_min_iff]
      exact ⟨by linarith,by linarith⟩
    | succ i ih =>
      intro ii
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ii))
        (by linarith : 0 ≤ m)).trans
        (capped_step hm hc (jump i ii) (lo i ii) (hi i ii))
  linarith only [chain q le_rfl,min_le_left (x q) (k q-2)]

end RareCylinders
