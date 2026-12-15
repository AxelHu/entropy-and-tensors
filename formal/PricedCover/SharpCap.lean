import PricedCover.Capped
import PricedCover.Balanced

/-! At each ring exponent the truncated staircase saturates the
balanced conversion bound. The proof only needs a cheap additive
cover, not an a priori characterization of all additive optima. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {m : ℕ} {I V : Type}

variable [Fintype I] [Nonempty I] {r n : ℕ}

theorem cap_witness (hm : m = Fintype.card I * n + r + 1) (hr : r ≤ Fintype.card I) :
    ∃ (N : ℕ) (c : (I → Fin N) → ℕ) (h : I → Fin N → ℕ),
      (∀ e, c e ≤ m) ∧ AddCover c h ∧
      2 * cost h = Fintype.card I * ((n+1)*(n+2)) ∧
      ∀ a, PowerCover c a →
        m * (2 * Fintype.card I * (n+1) + 1 - m) ≤ 2 * cost a := by
  let N := m * (Fintype.card I * (n+1))
  let d := stairs N (fun _ : I => n+1) (unitStep I)
  have small (i : I) : n + 1 ≤ N := by
    have e : 0 < m := by omega
    exact (Nat.le_mul_of_pos_left (n+1) Fintype.card_pos).trans
      (Nat.le_mul_of_pos_left _ e)
  have card : cost d = Fintype.card I * (n+1) := by
    unfold d
    rw [stair_exponent (n:=fun _ => n+1) small]
    simp [unitStep]
  refine ⟨N,clipped m d,height d,fun e => min_le_left _ _,fun e => min_le_right _ _,?_,?_⟩
  · unfold cost
    rw [mul_sum]
    have b (i : I) : 2 * (∑ v, height d i v) = (n+1)*(n+2) := by
      exact (stair_cost (n:=fun _ => n+1) (w:=unitStep I) small
        (fun _ => Nat.zero_lt_one) i).trans (one_mul _)
    simp_rw [b]
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  intro a ha
  have one (i : I) (v : Fin N) : d i v ≤ 1 := by simp [d,stairs,unitStep]; split <;> omega
  have le := unit_clip d a one (m:=m) (by rw [card,Fintype.card_fin]) ha
  rw [card] at le
  have pol : m * (2 * Fintype.card I * (n+1) + 1 - m) + m * (m - 1) =
      2*m*(Fintype.card I*(n+1)) := by
    rw [←mul_add,show 2*Fintype.card I*(n+1)+1-m+(m-1)=2*Fintype.card I*(n+1) by
      rw [hm];ring_nf;omega]
    ring
  omega

variable [Fintype V] [DecidableEq I]

theorem cap_bound (hm : m = Fintype.card I*n+r+1) (hr : r ≤ Fintype.card I)
    {c : (I → V) → ℕ} (hc : ∀ e, c e ≤ m)
    {h : I → V → ℕ} (hh : AddCover c h) :
    ∃ a, PowerCover c a ∧
      Fintype.card I*((n+1)*(n+2))*cost a ≤
      m * (2 * Fintype.card I * (n+1) + 1 - m) * cost h := by
  obtain ⟨a,ha,_,mass⟩ := balanced_conversion h hm hr
  refine ⟨a,?_,?_⟩
  · intro e
    obtain ⟨i,hi⟩ := ha e
    exact ⟨i,(le_min (hc e) (hh e)).trans hi⟩
  have q : 2 * Fintype.card I * (n+1) + 1 - m + r = Fintype.card I * (n+2) := by
    rw [hm]
    ring_nf
    omega
  apply Nat.le_of_add_le_add_right (b:=m*r*cost h)
  rw [←add_mul,←mul_add,q,←mul_assoc m (Fintype.card I)]
  exact mass

end
end PricedCover
