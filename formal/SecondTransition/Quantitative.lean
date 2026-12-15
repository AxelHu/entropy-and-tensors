import SecondTransition.Displacement

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {j : ℕ} {z : ℝ}

def deficit (h : ℕ) (z : ℝ) := profit h P.time z - P.step * ∑ i ∈ I, P.actual h 0 i

lemma gap_le_deficit (h : ℕ) (z : ℝ) : P.gap h z ≤ P.deficit h z :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ hi => P.actual_bound h hi) P.step_pos.le) _

lemma gap_total (hh : 2 ≤ h) (T : Peak h P.time z)
    (hj : j ∈ I) (_ht : P.optimal h j) :
    P.step * (∑ i ∈ I, P.pointGap h z j i) ≤ 2*P.time*P.deficit h z := by
  have he := P.accounting 1 h (P.yieldAt 1 h j) j
  have hs : 0 ≤ P.spent j :=
    (P.balance_nonneg j).trans (show P.balance j ≤ P.spent j from min_le_right ..)
  have hx : P.time*P.yieldAt 1 h j-P.spent j*P.fee 1 h j ≤ profit h P.time z := by
    rcases (P.rent_nonneg 1 h hj).eq_or_lt with h₀|h₀
    · rw [←h₀,mul_zero,zero_sub]
      exact (neg_nonpos.mpr (mul_nonneg hs (P.fee_nonneg zero_le_one h hj))).trans T.winning.le
    obtain ⟨y,hy,_,_,_,hy',_,h₄⟩ := paid_point hh zero_le_one (P.w0 j hj)
      (P.w1 hj) (P.capped j) (P.balance_le hj) h₀
    rw [radial_one] at h₄
    have h₅ := (mul_le_mul_of_nonneg_left (T.upper hy) (sq_nonneg (P.balance j))).trans
      (mul_le_of_le_one_left T.winning.le (pow_le_one₀ hy'.le (P.capped j)))
    have h₆ := mul_le_mul_of_nonneg_right (show P.balance j ≤ P.spent j from min_le_right ..)
      (P.fee_nonneg zero_le_one h hj)
    unfold yieldAt fee
    unfold fee at h₆
    linarith only [h₄,h₅,h₆]
  have hu : P.step*(∑ i ∈ I, P.slack 1 h (P.yieldAt 1 h j) j i) ≤ P.gap h z := by
    unfold gap revenue
    linarith only [he,hx]
  unfold pointGap
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have hv := mul_le_mul_of_nonneg_left (P.gap_le_deficit h z) P.time_nonneg
  have hw := mul_le_mul_of_nonneg_left hu P.time_nonneg
  rw [mul_add,←mul_assoc,show P.step*(I.card:ℝ) = P.time from rfl]
  linarith only [hv,hw]

lemma total_bound {A L : ℝ} {h : ℕ} (T : Peak h P.time z) (hh : 2 ≤ h)
    (hj : j ∈ I) (ht : P.optimal h j) (hL : 0 ≤ L) {f : ℕ → ℝ}
    (hb : ∀ i ∈ I, A*f i ≤ L*P.pointGap h z j i) :
    A*P.step*(∑ i ∈ I, f i) ≤ 2*L*P.time*P.deficit h z := by
  have hs := sum_le_sum hb
  rw [←mul_sum,←mul_sum] at hs
  linarith only [mul_le_mul_of_nonneg_left hs P.step_pos.le,
    mul_le_mul_of_nonneg_left (P.gap_total hh T hj ht) hL]

theorem quantitative (hh : 2 ≤ h) (T : Peak h P.time z) :
    let M := profit h P.time z
    let G := P.deficit h z
    M*P.step*(∑ i ∈ I, P.widthLoss i) ≤ 2*P.time*G ∧
    M*P.step*(∑ i ∈ I, P.reuseLoss z i) ≤ 6*P.time*G ∧
    M^2*P.step*(∑ i ∈ I, P.displaced z i) ≤ 20*P.time^2*G := by
  rcases I.eq_empty_or_nonempty with hi|hi
  · simp [hi,time]
  obtain ⟨j,hj,ht⟩ := exists_max_image I (P.yieldAt 1 h) hi
  have h₁ := P.total_bound T hh hj ht zero_le_one
    (f := P.widthLoss) (A := profit h P.time z)
    (fun i hi => by rw [one_mul];exact P.width_loss hh T hi hj ht)
  have h₂ := P.total_bound T hh hj ht (by norm_num : (0:ℝ) ≤ 3)
    (f := P.reuseLoss z) (A := profit h P.time z)
    (fun i hi => P.reuse_loss hh T hi hj ht)
  have h₃ := P.total_bound T hh hj ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) P.time_nonneg)
    (f := P.displaced z) (A := (profit h P.time z)^2)
    (fun i hi => P.displacement_loss hh T hi hj ht)
  dsimp only
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

end Profile


end SecondTransition
end
