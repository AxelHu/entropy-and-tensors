import GraphMenus.Energy

/-! Dilation of pair-cover radii for arbitrary nonnegative weights. -/
open Finset
noncomputable section
namespace GraphMenus
variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X] [Nonempty X]

theorem weighted_core (hX : CN X) (x : ι → X) {P c : ℝ}
    (hp : 0 ≤ P) (hc : 1 ≤ c) {w r : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) (hb : 0 < ∑ i, w i * (r i)^2)
    (cover : ∀ i j, dist (x i) (x j) ≤ r i + r j)
    (test : ∀ z, P ≤ ∑ i, w i * r i * dist z (x i))
    (cost : (2-c^2)*(∑ i, w i*r i)^2 ≤ 2*(∑ i, (w i*r i)^2)) :
    P ≤ c*(∑ i, w i * (r i)^2) := by
  set S := ∑ i, w i
  set A := ∑ i, w i*r i
  set B := ∑ i, w i * (r i)^2
  set V := ⨅ z, moment w x z
  have hv : S * V ≤ S * B + A^2 - 2 * ∑ i, (w i*r i)^2 := by
    have h1 := variance hX hw hs x
    have h2 := pair_bound hw x r cover
    change 2*S*V ≤ _ at h1
    change _ ≤ 2*S*B+2*A^2 at h2
    linarith
  have hA : A^2 ≤ S * B := by
    simpa using weighted_schwarz hw (fun _ => 1) r
  have hz : 0 ≤ c^2-1 := by nlinarith
  have hV : V ≤ c^2 * B := (mul_le_mul_iff_right₀ hs).mp
    (by linarith only [hv, cost, mul_le_mul_of_nonneg_left hA hz])
  have hP : P^2 ≤ B * V := moment_bound hw x r hp test hb
  have h0 : 0 ≤ c * B := mul_nonneg (by linarith) hb.le
  nlinarith only [hP, h0, hp, mul_le_mul_of_nonneg_left hV hb.le]

theorem weighted_bound (hX : CN X) (x : ι → X) (a r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i)
    (cover : ∀ i j, dist (x i) (x j) ≤ r i + r j)
    {P c : ℝ} (hp : 0 ≤ P) (test : ∀ z, P ≤ ∑ i, a i * dist z (x i))
    (hc : 1 ≤ c) (cost : (2-c^2)*(∑ i, a i)^2 ≤ 2*(∑ i, (a i)^2)) :
    P ≤ c*(∑ i, a i * r i) := by
  by_cases h : ∃ i, r i = 0
  · obtain ⟨i,hi⟩ := h
    apply (test (x i)).trans
    apply le_trans _ (le_mul_of_one_le_left (sum_nonneg fun j _ => mul_nonneg (ha j) (hr j)) hc)
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by simpa [hi] using cover i j) (ha j)
  push Not at h
  have hpr : ∀ i, 0 < r i := fun i => lt_of_le_of_ne (hr i) (Ne.symm (h i))
  by_cases hn : ∃ i, 0 < a i
  · obtain ⟨i,hi⟩ := hn
    let w := fun j => a j / r j
    have hw : ∀ j, 0 ≤ w j := fun j => div_nonneg (ha j) (hr j)
    have hw' : 0 < w i := div_pos hi (hpr i)
    have hs := sum_pos' (s := univ) (fun j _ => hw j) ⟨i,mem_univ _,hw'⟩
    have hb := sum_pos' (s := univ) (f := fun j => w j * (r j)^2)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos hw' (sq_pos_of_pos (hpr i))⟩
    have he : ∀ j, w j * r j = a j := fun j => div_mul_cancel₀ _ (h j)
    have he' : ∀ j, w j * (r j)^2 = a j * r j := fun j => by
      rw [sq, ← mul_assoc, he]
    have hh := weighted_core hX x hp hc hw hs hb cover
      (by simpa only [he] using test)
      (by simpa only [he] using cost)
    simpa only [he'] using hh
  · push Not at hn
    have he : ∀ i, a i = 0 := fun i => le_antisymm (hn i) (ha i)
    simpa [he] using test (Classical.arbitrary X)

end GraphMenus
