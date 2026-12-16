import Pruning.Transfer

/-! Dependent rounding with negative pair correlations. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical

theorem rounding {I : Type} [Fintype I] {K : ℕ} (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hk : ∑ i, p i ≤ K) :
    ∃ L : Mix (I → ℝ), L.all (fun q =>
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ #(alive q) ≤ K) ∧
      (∀ i, L.avg (fun q => q i) = p i) ∧
      (∀ i j, i ≠ j → L.avg (fun q => q i * q j) ≤ p i * p j) := by
  generalize hn : #(fractional p) = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hs : #(fractional p) ≤ 1
    · exact ⟨.sure p,⟨hp,terminal (fun i => (hp i).1) hk hs⟩,fun _ => rfl,fun _ _ _ => le_rfl⟩
    obtain ⟨i,hi,j,hj,hnij⟩ := one_lt_card.mp (lt_of_not_ge hs)
    obtain ⟨gi,mi,ei,ti⟩ := move_step hp hi hj hnij
    obtain ⟨gj,mj,ej,tj⟩ := move_step hp hj hi hnij.symm
    obtain ⟨L,hL,eL,bL⟩ := ih _ (ti.trans_eq hn) _ mi (ei.trans_le hk) rfl
    obtain ⟨R,hR,eR,bR⟩ := ih _ (tj.trans_eq hn) _ mj (ej.trans_le hk) rfl
    let a := gap p j i / (gap p i j + gap p j i)
    have gp := add_pos gi gj
    have ha : 0 ≤ a := div_nonneg gj.le gp.le
    have hu : a ≤ 1 := (div_le_one gp).mpr (le_add_of_nonneg_left gi.le)
    have hb : 1-a = gap p i j / (gap p i j + gap p j i) := by
      unfold a; field_simp; ring
    refine ⟨.flip a ha hu L R,⟨hL,hR⟩,?_,?_⟩
    · intro x
      rw [Mix.avg,eL,eR,hb]
      unfold a move
      rw [slope_swap i j]
      field_simp
      ring
    · intro x y hxy
      rw [Mix.avg,hb]
      refine (add_le_add (mul_le_mul_of_nonneg_left (bL x y hxy) ha)
        (mul_le_mul_of_nonneg_left (bR x y hxy) (div_nonneg gi.le gp.le))).trans ?_
      have he : a * (move p i j x * move p i j y) +
          gap p i j / (gap p i j + gap p j i) * (move p j i x * move p j i y) =
          p x * p y + (gap p i j * gap p j i) * (slope i j x * slope i j y) := by
        unfold a move
        rw [slope_swap i j x,slope_swap i j y]
        field_simp
        ring
      rw [he]
      exact add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg gi.le gj.le) (slope_mixed hxy))

end Pruning
