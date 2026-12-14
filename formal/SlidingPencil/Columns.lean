import SlidingPencil.Grid

/-! Sharpness family. A single cyclic observation of d+1 different lengths. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

namespace Sharp
variable {M d : ℕ}

abbrev Family (p M d : ℕ) :=
  (j : Fin (d+1)) → ZMod (p^(M+2*j.val+1))

abbrev Target (p M d : ℕ) := ZMod (p^(M+d+1))

variable [NeZero p]

def marker (p M d : ℕ) [NeZero p] : Family p M d →+ Target p M d where
  toFun x := ∑ i, ((p^(d-i.val) * (x i).val:ℕ) : Target p M d)
  map_zero' := by simp
  map_add' := by
    intro x y
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply,←Nat.cast_add,←Nat.mul_add,ZMod.natCast_eq_natCast_iff]
    have hd : p^(M+d+1) ∣ p^(d-i.val)*p^(M+2*i.val+1) := by
      rw [←pow_add];exact pow_dvd_pow p (by omega)
    apply Nat.ModEq.of_dvd hd
    apply Nat.ModEq.mul_left'
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

def source (p M d : ℕ) [NeZero p] : Submodule ℤ (Family p M d) :=
  (marker p M d).toIntLinearMap.ker

lemma kill {n t : ℕ} (z : ZMod (p^n)) :
    p^t • z = 0 ↔ p^n ∣ p^t*z.val := by
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul]

lemma divide_out {n t : ℕ} (z : ZMod (p^n)) (h : p^t • z = 0) :
    p^(n-t) ∣ z.val := by
  by_cases h' : n ≤ t
  · simp [Nat.sub_eq_zero_of_le h']
  have hc := (kill _).mp h
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < p^t from pow_pos (NeZero.pos p) _)
  rwa [←pow_add,Nat.add_sub_of_le (le_of_not_ge h')]

lemma factor {n t : ℕ} (ht : t ≤ n) (z : ZMod (p^(n+1))) (h : p • z = 0) :
    ∃ y, p^t • y = z := by
  have hz : p^t ∣ z.val :=
    (pow_dvd_pow p (show t ≤ n+1-1 by omega)).trans (divide_out (t:=1) z (by simpa using h))
  obtain ⟨a,ha⟩ := hz
  exact ⟨(a:ZMod (p^(n+1))),by rw [nsmul_eq_mul,←Nat.cast_mul,←ha,ZMod.natCast_zmod_val]⟩

lemma on_marker (y : Family p M d) (t : ℕ) :
    p^t • marker p M d y =
      ∑ j, ((p^(t+(d-j.val))*(y j).val:ℕ) : Target p M d) := by
  change p^t • (∑ i, ((p^(d-i.val) * (y i).val:ℕ) : Target p M d)) = _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [nsmul_eq_mul,←Nat.cast_mul,pow_add p t (d-j.val),mul_assoc]

end Sharp
end
end SlidingPencil
