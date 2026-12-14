import ReplicaBounds.Walsh
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Simultaneous residue correction: use many isolated characters in
one Walsh bundle. Orthogonality bounds its cost by the Euclidean
rather than the taxicab norm of the residues.
-/
namespace ReplicaBounds.Walsh
open Finset

variable {E J : Type*} [AddCommGroup E] [Fintype E] [Fintype J]
    (f : J → E →+ Bit) (c : J → ℤ)

def bundle (x : E) := ∑ j, c j * -sign (f j x)

theorem total (nz : ∀ j, f j ≠ 0) : ∑ x, bundle f c x = 0 := by
  unfold bundle; rw [sum_comm]
  simp_rw [← mul_sum,sum_neg_distrib,fun j => vanishes _ (nz j),neg_zero,mul_zero]
  simp

theorem drop (nz : ∀ j, f j ≠ 0) (g : E →+ Bit) (miss : ∀ j, f j ≠ g) :
    ∑ x, bundle f c x * u (g x) = 0 := by
  unfold bundle
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, fun j => isolate (f j) g (nz j) (miss j)]
  simp

theorem fix (nz : ∀ j, f j ≠ 0) (inj : Function.Injective f) (k : J) :
    2 * (∑ x, bundle f c x * u (f k x)) = c k * Fintype.card E := by
  classical
  unfold bundle
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm,sum_eq_single k]
  · rw [← mul_sum,mul_left_comm,recover (f k) (nz k)]
  · intro j _ jk
    rw [← mul_sum,isolate _ _ (nz j) (inj.ne jk),mul_zero]
  · simp

theorem energy (inj : Function.Injective f) :
    ∑ x, bundle f c x ^ 2 = (Fintype.card E : ℤ) * ∑ j, (c j)^2 := by
  classical
  let g (j : J) (x : E) := c j * -sign (f j x)
  have p (i j : J) (x : E) :
      g i x * g j x = c i * c j * (sign (f i x) * sign (f j x)) := by
    unfold g; ring
  have e (j : J) : ∑ x, g j x * bundle f c x = Fintype.card E * (c j)^2 := by
    change ∑ x, g j x * (∑ i, g i x) = _
    simp_rw [mul_sum,p]
    rw [sum_comm,sum_eq_single j]
    · simp [sign_sq,pow_two]
    · intro i _ ij
      rw [← mul_sum,orth _ _ (inj.ne ij.symm),mul_zero]
    · simp
  rw [mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [pow_two]
    lhs
    change ∑ j, g j x
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => e i

theorem cost (inj : Function.Injective f) :
    (∑ x, |bundle f c x|)^2 ≤
       (Fintype.card E : ℤ)^2 * ∑ j, (c j)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset E) (fun _ => (1:ℤ))
    (fun x => |bundle f c x|)
  simpa [sq_abs,energy f c inj,pow_two (Fintype.card E : ℤ),mul_assoc] using h

end ReplicaBounds.Walsh
