import PowerCrust.Amplify
import PowerCrust.Gap

/-! Tuning the first run so that the code scale is the large side of the gap. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

lemma small_tag (n : ℕ) {z : E} (hz : z ∈ K) (hy : z.2.1 ≤ p^(8*n+4)) :
    z.2.2 ≤ p^(3*n) := by
  induction n generalizing z with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    exact (K_sub hz).2.2.2
  | succ n ih =>
    rw [K_invariant] at hz
    rcases hz with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · dsimp only [F] at hy ⊢
      rw [show 8*(n+1)+4 = 8+(8*n+4) by omega,pow_add] at hy
      rw [show 3*(n+1) = 3+3*n by omega,pow_add]
      exact mul_le_mul_of_nonneg_left (ih hx ((mul_le_mul_iff_right₀ (pw 8)).mp hy))
        (pw _).le
    · have h := hy.trans (pm (show 4 ≤ 8*(n+1)+4 by omega))
      dsimp [p,G] at h
      linarith [(K_sub hx).1.2]

lemma ratio_choice {u : ℝ} {l n : ℕ} (hu : 0 < u) (he : u ≤ p^(4*l+8*n+4)) :
    ∃ k : ℕ, l+8*n+3 ≤ k ∧
      p^(3*(l+k+1)) ≤ p^(2*(k+1))*u ∧
      p^(2*(k+1))*u ≤ 4*p^(3*(l+k+1)) := by
  classical
  have ex : ∃ j : ℕ, p^j ≤ u := by
    obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hu pl
    exact ⟨j,hj.le⟩
  let j := Nat.find ex
  have hj : p^j ≤ u := Nat.find_spec ex
  have hm : 4*l+8*n+4 ≤ j := by
    by_contra! h
    have ht := (hj.trans he).trans (pm (show j+1 ≤ 4*l+8*n+4 by omega))
    rw [pow_succ] at ht
    exact (mul_lt_of_lt_one_right (pw j) pl).not_ge ht
  let k := j-3*l-1
  have hk : l+8*n+3 ≤ k := by dsimp [k];omega
  have hr : u ≤ p^(j-1) := le_of_not_ge (Nat.find_min ex (m:=j-1) (by
    change j-1 < j; omega))
  refine ⟨k,hk,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hj (pw _).le)
    rw [←pow_add,show 2*(k+1)+j = 3*(l+k+1) by dsimp [k];omega]
  · apply le_trans (mul_le_mul_of_nonneg_left hr (pw _).le)
    rw [←pow_add,show 3*(l+k+1) = (2*(k+1)+(j-1))+1 by dsimp [k];omega,pow_succ]
    rw [show (4:ℝ)* (p^(2*(k+1)+(j-1))*p) = p^(2*(k+1)+(j-1)) by unfold p;ring]
end

end PowerCrust
