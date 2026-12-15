import SteinerMatching.Sums
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset

/-! Reciprocal weights and lower bounds on the mass of small sides. -/
noncomputable section
open Finset
namespace SteinerMatching
variable {ι : Type*}

lemma cauchy (s : Finset ι) (p q a : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (ha : ∀ i ∈ s, a i ^ 2 ≤ p i * q i) :
    (∑ i ∈ s, a i)^2 ≤ (∑ i ∈ s, p i)*(∑ i ∈ s, q i) := by
  have ht : |∑ i ∈ s, a i| ≤ ∑ i ∈ s, Real.sqrt (p i)*Real.sqrt (q i) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← Real.sqrt_mul (hp i hi),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (ha i hi)
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))
  rw [sum_congr (s₂ := s) rfl (fun i hi => Real.sq_sqrt (hp i hi)),
      sum_congr (s₂ := s) rfl (fun i hi => Real.sq_sqrt (hq i hi))] at hc
  exact (sq_le_sq.mpr (ht.trans (le_abs_self _))).trans hc

lemma cauchy_weights (s : Finset ι) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    (s.card:ℝ)^2 ≤ (∑ i ∈ s, r i)*(∑ i ∈ s, (r i)⁻¹) := by
  have hc := cauchy s r (fun i => (r i)⁻¹) (fun _ => 1)
    (fun i _ => (hr i).le) (fun i _ => (inv_pos.mpr (hr i)).le)
    (by intro i _; simp [(hr i).ne'])
  simpa using hc

variable [Fintype ι]
lemma spread {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hR : ∑ i, r i = 1) :
    (Fintype.card ι : ℝ)^2 ≤ ∑ i, (r i)⁻¹ := by
  simpa [hR] using cauchy_weights univ hr

variable [DecidableEq ι]
lemma side_sum (s : Finset ι) : (s.card:ℝ)+(sᶜ.card:ℝ) = Fintype.card ι := by
  norm_cast
  rw [card_compl, Nat.add_sub_of_le (card_le_univ _)]

lemma lower_three {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hR : ∑ i, r i = 1)
    (s : Finset ι) (hs : s.card = 3) {b : ℝ} (hb : (∑ i, (r i)⁻¹) ≤ b) :
    radius (Fintype.card ι) b ≤ ∑ i ∈ s, (r i)⁻¹ := by
  let t := ∑ i ∈ s, (r i)⁻¹
  let k : ℝ := Fintype.card ι
  have ht : 0 ≤ t := sum_nonneg fun i _ => (inv_pos.mpr (hr i)).le
  have hp : 0 < ∑ i ∈ s, r i := sum_pos (fun i _ => hr i) (card_pos.mp (by omega))
  have he : (sᶜ.card:ℝ) = k-3 := by
    have h := side_sum s
    rw [hs, Nat.cast_ofNat] at h
    unfold k; linarith
  have hl : 9 ≤ (∑ i ∈ s, r i)*t := by
    have h := cauchy_weights s hr
    rw [hs] at h
    norm_num at h
    exact h
  have hh : (∑ i ∈ sᶜ, r i) = 1 - (∑ i ∈ s, r i) := by
    linarith [sum_add_sum_compl s r]
  have hc : ∀ e, e ≤ t → 9/(1-(k-3)^2/(b-e)) ≤ t := by
    intro e he'
    have hu : (∑ i ∈ sᶜ, (r i)⁻¹) ≤ b-e := by
      unfold t at he'
      linarith [sum_add_sum_compl s (fun i => (r i)⁻¹)]
    have hx := (cauchy_weights sᶜ hr).trans (mul_le_mul_of_nonneg_left hu
      (sum_nonneg fun i _ => (hr i).le))
    rw [he] at hx
    have hv : (k-3)^2/(b-e) ≤ ∑ i ∈ sᶜ, r i := by
      have ho : 0 ≤ b-e := le_trans (sum_nonneg fun i _ => (inv_pos.mpr (hr i)).le) hu
      rcases ho.eq_or_lt with hm|hm
      · rw [← hm,div_zero]
        exact sum_nonneg fun i _ => (hr i).le
      exact (div_le_iff₀ hm).mpr hx
    rw [hh] at hv
    have ht' : ∑ i ∈ s, r i ≤ 1-(k-3)^2/(b-e) := by linarith
    exact (div_le_iff₀ (hp.trans_le ht')).mpr (by
      linarith only [hl,mul_le_mul_of_nonneg_right ht' ht])
  simpa only [sub_zero,radius] using hc _ (hc 0 ht)

lemma lower_side {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hR : ∑ i, r i = 1)
    (s : Finset ι) (hs : 3 ≤ s.card) {b : ℝ} (hb : (∑ i, (r i)⁻¹) ≤ b) :
    radius (Fintype.card ι) b ≤ ∑ i ∈ s, (r i)⁻¹ := by
  obtain ⟨a,ha,hc⟩ := exists_subset_card_eq hs
  exact (lower_three hr hR a hc hb).trans (sum_le_sum_of_subset_of_nonneg ha
    fun i _ _ => (inv_pos.mpr (hr i)).le)

end SteinerMatching
