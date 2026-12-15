import GraphMenus.Trim

/-! Identities for the clamped first and reciprocal moments. -/
open Finset
noncomputable section
namespace GraphMenus.Trim
variable {ι : Type*} [Fintype ι]

theorem radius_sum (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i = Fintype.card ι) :
    (Fintype.card ι:ℝ) ≤ ∑ i, rad (r i) ∧ ∑ i, rad (r i) ≤ 101/100*Fintype.card ι := by
  constructor
  · exact hs.ge.trans (sum_le_sum (fun _ _ => le_max_left _ _))
  · have h := sum_le_sum (s:=univ) (fun i _ =>
      show rad (r i) ≤ r i+1/100 from max_le (by linarith) (by linarith [hr i]))
    rw [sum_add_distrib,hs,sum_const,card_univ,nsmul_eq_mul] at h
    linarith

theorem defect_sum (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i = Fintype.card ι) {u : ℝ} (hu : 1 ≤ u)
    (hm : ∑ i, rad (r i) = Fintype.card ι*u) :
    9000*((∑ i, rad (r i))-Fintype.card ι) ≤ ∑ i, defect u (r i) ∧
    ∑ i, defect u (r i) = u * (∑ i, wt (r i))-Fintype.card ι := by
  constructor
  · have h := sum_le_sum (s:=univ) (fun i _ => clamp hu (hr i))
    rw [← mul_sum,sum_sub_distrib,hs] at h
    exact h
  · simp only [defect,div_eq_mul_inv,sum_sub_distrib,sum_add_distrib,
      ← mul_sum,← sum_mul,hm,sum_const,card_univ,nsmul_eq_mul]
    have hp : 0 < u := by linarith
    field_simp
    ring

theorem inv_budget (r : ι → ℝ) (hk : (3:ℝ) ≤ Fintype.card ι)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = Fintype.card ι) :
    0 < ∑ i, wt (r i) ∧ 1/100 ≤ (∑ i,rad (r i))/(∑ i,wt (r i)) ∧
    (∑ i,rad (r i))/(∑ i,wt (r i)) ≤ 2 := by
  have hw : ∀ i, 0 ≤ wt (r i) := fun _ => (wt_pos _).le
  have hn : (0:ℝ) ≤ ∑ i, wt (r i) := sum_nonneg fun _ _ => hw _
  have hsq : ∀ i, wt (r i)*(rad (r i))^2 = rad (r i) :=
    fun i => by rw [sq,← mul_assoc,wt_mul,one_mul]
  have h := weighted_schwarz hw (fun _ => 1) (fun i => rad (r i))
  simp only [mul_one,wt_mul,one_pow,hsq,sum_const,card_univ,nsmul_eq_mul] at h
  obtain ⟨hl,hu⟩ := radius_sum r hr hs
  have hp : 0 < ∑ i, wt (r i) := by
    by_contra! he
    rw [he.antisymm hn] at h
    nlinarith
  refine ⟨hp,(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · have hv := sum_le_sum (s:=univ) (fun i _ => wt_bound (r i))
    rw [sum_const,card_univ,nsmul_eq_mul] at hv
    linarith
  · apply (mul_le_mul_iff_left₀ (show 0 < ∑ i, rad (r i) by linarith)).mp
    nlinarith only [h,pow_le_pow_left₀ (show 0 ≤ ∑ i, rad (r i) by linarith) hu 2,
      sq_nonneg (Fintype.card ι:ℝ)]
end GraphMenus.Trim
