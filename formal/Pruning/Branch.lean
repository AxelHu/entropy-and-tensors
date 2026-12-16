import Pruning.Rescale

/-! Power-budget thinning at a node, including zero mass and inactive slots. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I : Type} [Fintype I]

theorem branch {a : ℝ} {K : ℕ} (ha : 0 < a) (hu : a < 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hk : (#(alive p) : ℝ)^a ≤ K) :
    ∃ G : Mix (I → ℝ), G.all (fun g =>
       (∀ i, 0 ≤ g i) ∧ #(univ.filter fun i => p i ≠ 0 ∧ g i ≠ 0) ≤ K) ∧
      (∀ i, G.avg (fun g => g i) = 1) ∧
      (∀ i j, i ≠ j → G.avg (fun g => g i*g j) ≤ 1) ∧
      (∀ i, G.avg (fun g => g i*g i) * (p i)^(1-a) ≤ (∑ i, p i)^(1-a)) := by
  let M := ∑ i, p i
  have hm : 0 ≤ M := sum_nonneg fun i _ => hp i
  have hmi (i : I) : p i ≤ M := single_le_sum (f:=p) (fun j _ => hp j) (mem_univ i)
  have ht := sub_pos.mpr hu
  let x := fun i => p i / M
  have hx (i : I) : 0 ≤ x i := div_nonneg (hp i) hm
  have hx1 (i : I) : x i ≤ 1 := by
    rcases hm.eq_or_lt with he|he
    · simp [x,←he]
    exact (div_le_one he).mpr (hmi i)
  have hx0 (i : I) (hi : p i ≠ 0) : 0 < x i := by
    have hv := lt_of_le_of_ne (hp i) hi.symm
    exact div_pos hv (hv.trans_le (hmi i))
  have hs : ∑ i, x i ≤ 1 := by
    unfold x
    rw [← sum_div]
    change M / M ≤ 1
    rcases hm.eq_or_lt with he|he
    · simp [←he]
    exact (div_le_one he).mpr le_rfl
  let w := fun i => (x i)^(1-a)
  have h0 (i : I) := Real.rpow_nonneg (hx i) (1-a)
  have h1 (i : I) := Real.rpow_le_one (hx i) (hx1 i) ht.le
  have hw : ∑ i, w i ≤ K := by
    have hx' : ∑ i : ↥(alive p), x i ≤ 1 := by
      rw [← sum_subtype (alive p) (fun _ => Iff.rfl) x]
      exact (sum_le_univ_sum_of_nonneg hx).trans hs
    have he := budget ha hu (fun i : ↥(alive p) => hx i) hx'
    rw [Fintype.card_coe] at he
    have hb : ∑ i ∈ alive p, w i ≤ K := by
      rw [sum_subtype (alive p) (fun _ => Iff.rfl) w]
      exact he.trans hk
    unfold alive at hb
    rw [sum_filter_of_ne] at hb
    · exact hb
    · intro i _ hi
      exact lt_of_le_of_ne (hp i) fun hn => hi (by simp [w,x,← hn,Real.zero_rpow ht.ne'])
  obtain ⟨L,hL,hw1,hw2⟩ := rounding w (fun i => ⟨h0 i,h1 i⟩) hw
  refine rescale h0 (fun i hi => Real.rpow_pos_of_pos (hx0 i hi) (1-a))
    (Real.rpow_nonneg hm _) ht ?_ hL hw1 hw2
  intro i
  rw [← Real.mul_rpow (hx i) hm]
  have hpM : x i * M = p i := by
    rcases hm.eq_or_lt with he|he
    · have hv : p i = 0 := le_antisymm ((hmi i).trans he.ge) (hp i)
      simp [hv,←he]
    exact div_mul_cancel₀ _ he.ne'
  rw [hpM]

end Pruning
