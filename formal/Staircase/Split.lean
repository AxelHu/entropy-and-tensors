import Staircase.Powers

/-! Finite address splitting. In the horizontal coordinate each shelf has a gap on both sides. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

noncomputable section

lemma split (f g : E → E) (h : K = f '' K ∪ g '' K) (n : ℕ)
    {w : E} (hw : w ∈ K) :
    ∃ z ∈ K, w = f^[n] z ∨ ∃ k < n, w = f^[k] (g z) := by
  induction n generalizing w with
  | zero => exact ⟨w,hw,Or.inl rfl⟩
  | succ n ih =>
    rw [h] at hw
    rcases hw with ⟨w,hw,rfl⟩|⟨w,hw,rfl⟩
    · obtain ⟨z,hz,e|⟨k,hk,e⟩⟩ := ih hw
      · exact ⟨z,hz,Or.inl (by rw [e,Function.iterate_succ_apply'])⟩
      · exact ⟨z,hz,Or.inr ⟨k+1,Nat.succ_lt_succ hk,by
          rw [e,Function.iterate_succ_apply']⟩⟩
    · exact ⟨w,hw,Or.inr ⟨0,Nat.succ_pos _,rfl⟩⟩

lemma shelf_near (n : ℕ) {z w : E} (hz : z ∈ K) (hw : w ∈ K)
    (h : |(G^[n] (F z)).1 - w.1| < (r^n)^2/128) :
    ∃ x ∈ K, w = G^[n] (F x) := by
  have hp := sq_pos_of_pos (pow_pos r_pos n)
  rw [abs_lt] at h
  obtain ⟨x,hx,e|⟨k,hk,e⟩⟩ :=
    split G F (K_invariant.trans (Set.union_comm _ _)) (n+1) hw
  · subst w
    have up := upper (n+1) (K_sub hx)
    rw [pow_succ r n] at up
    have lo := lower n (K_sub hz)
    unfold r at *
    exfalso; linarith
  · rcases (Nat.le_of_lt_succ hk).eq_or_lt with e'|hlt
    · subst k
      exact ⟨x,hx,e⟩
    subst w
    have hr := pow_le_pow_of_le_one r_pos.le r_lt.le (Nat.succ_le_of_lt hlt)
    have hr2 := pow_le_pow_left₀ (pow_pos r_pos n).le hr 2
    rw [pow_succ r k] at hr2
    have up := upper n (F_maps (K_sub hz))
    have lo := lower k (K_sub hx)
    unfold r at *
    exfalso;linarith

lemma F_near (n : ℕ) {z w : E} (hz : z ∈ K) (hw : w ∈ K)
    (h : |(F^[n] z).1 - w.1| < r^n/4) : ∃ x ∈ K, w = F^[n] x := by
  obtain ⟨x,hx,e|⟨k,hk,e⟩⟩ := split F G K_invariant n hw
  · exact ⟨x,hx,e⟩
  subst w
  rw [F_hor,F_hor,abs_lt] at h
  have hr := pow_le_pow_of_le_one r_pos.le r_lt.le (Nat.succ_le_of_lt hk)
  rw [pow_succ r k] at hr
  have hn := pow_pos r_pos n
  have hs := mul_le_mul_of_nonneg_left (K_sub hz).1.2 hn.le
  have ht := mul_le_mul_of_nonneg_left (G_bound (K_sub hx)).1.1 (pow_pos r_pos k).le
  unfold r at *
  exfalso; linarith
end

end Staircase
