import SlidingPencil.Columns

/-! A triangular test on the socle of the label. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

namespace Sharp
variable {M d : ℕ} [NeZero p]

lemma triangular (y : Family p M d) (i : Fin (d+1))
    (h : p^(M+2*i.val+1) • y = 0) (hy : p^(M+i.val) • marker p M d y = 0) :
    p^(M+2*i.val) • y i = 0 := by
  rw [on_marker, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hy
  · rw [ZMod.natCast_eq_zero_iff,show M+i.val+(d-i.val)=M+d by omega,
      pow_succ p (M+d),Nat.mul_dvd_mul_iff_left (pow_pos (NeZero.pos p) _)] at hy
    rw [kill]
    exact dvd_trans (dvd_of_eq (pow_succ p (M+2*i.val))) (Nat.mul_dvd_mul_left _ hy)
  intro j _ hj
  rw [ZMod.natCast_eq_zero_iff]
  rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun e => hj (Fin.ext e)) with l|l
  · exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
  have hz : p^(M+2*i.val+1) • y j = 0 := congrFun h j
  have k := Nat.mul_dvd_mul_left (p^(M+i.val+(d-j.val))) (divide_out (n:=M+2*j.val+1) _ hz)
  rw [←pow_add] at k
  exact (pow_dvd_pow p (by omega)).trans k

lemma socle_root (w : Family p M d) (i : Fin (d+1))
    (h : p • w = 0) (hi : ∀ j < i, w j = 0) :
    ∃ y : Family p M d, p^(M+2*i.val) • y = w := by
  have hroot (j : Fin (d+1)) : ∃ y : ZMod (p^(M+2*j.val+1)), p^(M+2*i.val) • y = w j := by
    by_cases l : j < i
    · exact ⟨0,by rw [hi j l,smul_zero]⟩
    exact factor (by omega) (w j) (congrFun h j)
  choose y hy using hroot
  exact ⟨y,funext hy⟩

lemma primary (p M d : ℕ) [NeZero p] : Primary p (Family p M d) := by
  intro x
  refine ⟨M+2*d+1,?_⟩
  ext1 i
  rw [Pi.smul_apply,Pi.zero_apply,kill]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _

end Sharp
end
end SlidingPencil
