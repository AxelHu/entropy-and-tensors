import ExtremeBalls.Cloud
import ExtremeBalls.Walk

/-! There is no improving direction for the entire designated active set. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}
namespace Scale
variable (s : Scale n) {I : Finset V} {u y : Space V}

lemma push (hne : I.Nonempty) (hy : ∀ i ∈ I, 0 < ⟪axis i-s.centre I,u⟫) :
    #I*s.c*⟪ray I,u⟫ < ⟪ray I,u⟫ := by
  have h := sum_lt_sum_of_nonempty (f:=fun _ => s.c*⟪ray I,u⟫)
    (g:=fun i => ⟪axis i,u⟫) hne (fun i hi => by
      have := hy _ hi
      rwa [s.toward_axis,sub_pos] at this)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← ray_left] at h
  exact h

lemma too_many (hi : #I=n+1) (h : ∀ i ∈ I, dist (axis i) y ^ 2 < s.rho) : False := by
  have he := s.push (card_pos.mp (by omega : 0 < #I)) (u:=y-s.centre I)
    (fun i hh => better ((h i hh).trans (s.larger hi hh)))
  rw [hi,Nat.cast_add,Nat.cast_one,s.unit,one_mul] at he
  exact he.false

lemma blocked (hn : 0 < n) (hi : #I=n) (hc : Iᶜ.Nonempty)
    (ha : ∀ i ∈ I, dist (axis i) y ^ 2 < s.rho)
    (hp : ∀ j : Fan I, dist (s.point I j) y ^ 2 < s.rho) : False := by
  let v := y-s.centre I
  have he := s.push (card_pos.mp (by omega : 0 < #I)) (u:=v)
    (fun i hh => better ((ha i hh).trans_eq (s.anchor hi hh).symm))
  rw [hi] at he
  have hpos : 0 < ⟪ray I,v⟫ := by
    by_contra! ht
    nlinarith [mul_nonpos_of_nonneg_of_nonpos s.shrink.le ht]
  have ht (j : Fan I) : 0 < ⟪tip I j,v⟫ := by
    have hu : 0 < ⟪s.point I j-s.centre I,v⟫ :=
      better ((hp j).trans_eq (s.on_cloud hi hc j).symm)
    rw [s.toward_cloud] at hu
    exact pos_of_mul_pos_right (by
      linarith [mul_pos (add_pos s.ap s.cp) hpos] : 0 < s.a/2 * ⟪tip I j,v⟫)
      (by linarith [s.ap])
  have hsum : 0 ≤ ⟪ray Iᶜ,v⟫ := by
    rw [ray_left]
    exact sum_nonneg fun i hi => (ht (some ⟨i,hi⟩)).le
  have hf := ht none
  rw [tip,real_inner_smul_left] at hf
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (back_pos hc).le) hsum).not_gt hf

end Scale

end ExtremeBalls
