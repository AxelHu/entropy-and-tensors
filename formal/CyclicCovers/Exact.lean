import CyclicCovers.Projection
import CyclicCovers.Sharp

/-! Equality, not just sharpness in the limit, at each pair (d, N).
The lower bounds are forced by the upper bound and vice versa. -/
namespace CyclicCovers

variable {d n N : ℕ} [NeZero N]

theorem cyclic_upper (hd : 2 ≤ d) {H : (Fin d → Fin n × ZMod N) → Prop}
    {C D} (hs : Closed H) (hc : Hits H C) (hi : OptimalInv H D) :
    let m := N - 1
    let L := level d m
    (d:ℤ)*L*(L+1:ℤ)*cost D ≤ 2*((d:ℤ)*L-m)*(N * (cost C:ℤ)) := by
  have h := upper hd (rotate_action _ _ N) (rotate_stable hs) hc
    (Y := D) (fun Z hz hf => hi.2.2 Z hz (rotate_fixed hf))
  rw [rotation_card] at h
  exact h

theorem squeeze {B K x y : ℤ} (hb : 0 < B) (hk : 0 < K)
    (h₁ : 2*x ≤ B) (h₂ : K ≤ y) (h₃ : B*y ≤ 2*K*x) :
    2*x = B ∧ y = K := by
  have hy := le_of_mul_le_mul_left
    (show B*y ≤ B*K by linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hk.le]) hb
  refine ⟨le_antisymm h₁ (le_of_mul_le_mul_left ?_ hk), le_antisymm hy h₂⟩
  linarith only [h₃, mul_le_mul_of_nonneg_left h₂ hb.le]

theorem attained (hd : 2 ≤ d) (N : ℕ) [NeZero N] :
    let L := level d (N-1)
    ∃ (n : ℕ) (H : (Fin d → Fin n × ZMod N) → Prop), ∃ C D,
      Closed H ∧ Optimal H C ∧ OptimalInv H D ∧ 0 < cost C ∧
      2*(cost C:ℤ) = (d:ℤ)*L*(L+1:ℤ) ∧
      (cost D:ℤ) = ((d:ℤ)*L-(N-1:ℕ))*N := by
  let m := N-1
  let L := level d m
  let r := d*L+1
  have hp := NeZero.pos N
  obtain ⟨hl,hu,hb⟩ := level_bounds hd m
  have hL : L ≤ N := by unfold L; unfold m at *; omega
  have hr : L ≤ r := by unfold r; nlinarith
  obtain ⟨h,⟨X,hX,hc⟩,hmn⟩ := example_family d r L N (Nat.lt_succ_self _) hL hr
  obtain ⟨C,D,hC,hD⟩ := minimum (by omega : 0 < d) (graph L N (n := r))
  have e : (m:ℤ) + 1 = N := by unfold m; omega
  have h₁ : 2*(cost C:ℤ) ≤ (d:ℤ)*L*(L+1:ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (hC.2 _ hX)).trans_eq hc
  have h₂ : ((d:ℤ)*L-m)*N ≤ cost D := by
    have t : ((d:ℤ)*L+1)*N ≤ (cost D:ℤ)+N*N := by exact_mod_cast hmn D hD.2.1 hD.1
    linarith only [t,congrArg (fun z : ℤ => z*N) e]
  have h₃ : (d:ℤ)*L*(L+1:ℤ)*cost D ≤ 2*(((d:ℤ)*L-m)*N)*(cost C:ℤ) := by
    rw [mul_assoc 2, mul_assoc ((d:ℤ)*L-m),← mul_assoc 2]
    exact cyclic_upper hd h hC.1 hD
  have hl' : (0:ℤ) < L := by unfold L; exact_mod_cast hl
  have hd' : (0:ℤ) < d := by omega
  have hk : (0:ℤ) < ((d:ℤ)*L-m)*N := by
    have hu' : m < d*L := by unfold L; omega
    exact mul_pos (sub_pos.mpr (by exact_mod_cast hu')) (by omega)
  refine ⟨r,_,C,D,h,hC,hD,positive hC hD ?_,squeeze (by positivity) hk h₁ h₂ h₃⟩
  exact_mod_cast hk.trans_le h₂

end CyclicCovers
