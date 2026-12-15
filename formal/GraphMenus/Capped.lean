import GraphMenus.TrimCost
import GraphMenus.TrimStats

/-! A capped dual estimate retaining the sharp constant. The optimal LP
dual has sparse excess; the paper verifies its pointwise bound by
the triangle inequality and gives the partition argument. -/
open Finset
noncomputable section
namespace GraphMenus.Trim

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X] [Nonempty X]

theorem energy (hX : CN X) (x : ι → X) (r : ι → ℝ)
    {F : ℝ} (hf : 0 ≤ F) (test : ∀ z, F ≤ ∑ i, dist z (x i))
    (hA : 0 < ∑ i, rad (r i)) (hW : 0 < ∑ i, wt (r i)) :
    F^2 ≤ ((∑ i,rad (r i))/(∑ i, wt (r i))) *
      ((∑ i, wt (r i) * ∑ j, wt (r j)*dist (x i) (x j)^2)/2) := by
  have hw : ∀ i, 0 ≤ wt (r i) := fun _ => (wt_pos _).le
  have hh : (∑ i, wt (r i)*(rad (r i))^2) = ∑ i, rad (r i) :=
    sum_congr rfl fun i _ => by rw [sq,← mul_assoc,wt_mul,one_mul]
  have h := moment_bound hw x (fun i => rad (r i)) hf
    (by simpa only [wt_mul, one_mul]) (hh.symm ▸ hA)
  rw [hh] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hW]
  have hv := variance hX hw hW x
  unfold moment at hv ⊢
  linarith only [mul_le_mul_of_nonneg_left hv hA.le]

theorem capped [DecidableEq ι] (hX : CN X) (x : ι → X) (k : ℕ)
    (hk : 3 ≤ k) (hcard : Fintype.card ι = k)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = (k:ℝ))
    (he : ∀ i j, excess (r i) (r j) (dist (x i) (x j)) ≤ 4)
    {F : ℝ} (hf : 0 ≤ F) (test : ∀ z, F ≤ ∑ i, dist z (x i)) :
    let d := fun i j => dist (x i) (x j)
    F ≤ inflation k*((1/100000)*(k+(total (s r d)-total (q r d))/(k-1))+
      (1-1/100000)*(k+200000/k*total (s r d))) := by
  subst k
  dsimp only
  let d : ι → ι → ℝ := fun i j => dist (x i) (x j)
  let k := (Fintype.card ι:ℝ)
  have h3 : 3 ≤ k := by unfold k;exact_mod_cast hk
  have h0 : 0 < k := by linarith
  obtain ⟨h1,h2⟩ := radius_sum r hr hs
  obtain ⟨hw,h4,h5⟩ := inv_budget r h3 hr hs
  let A := ∑ i,rad (r i)
  let W := ∑ i,wt (r i)
  let u := A/k
  have hu : 1 ≤ u := (le_div_iff₀ h0).mpr (by simpa using h1)
  have hv : u ≤ 101/100 := (div_le_iff₀ h0).mpr h2
  have hA : A = k*u := (mul_div_cancel₀ A h0.ne').symm
  have hW : A/W*W=A := div_mul_cancel₀ A hw.ne'
  have ha : 0 < A := h0.trans_le h1
  obtain ⟨hz,hz'⟩ := defect_sum r hr hs hu hA
  have hq : 0 ≤ total (q r d) := by
    apply div_nonneg _ (by norm_num)
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    unfold q; split
    · exact le_rfl
    · exact le_max_right _ _
  have he' : 0 ≤ total (s r d) :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _) (by norm_num)
  have hc := sq_inflation (show 2 ≤ Fintype.card ι by omega)
  refine mix h3 (one_le_inflation (show 2 ≤ Fintype.card ι by omega))
    (by rw [hc];exact sub_le_self _ (div_nonneg (by norm_num) h0.le)) hq he' ?_
  refine cap_square h3 hA hW hz' hc h1 h2 hz h4 h5 hq he' ?_
  have hb := sum_bound r d hu hv (fun _ _ => dist_nonneg) (fun _ => dist_self _) he
  have hn := energy hX x r hf test ha hw
  have hz0 : 0 ≤ A/W := div_nonneg ha.le hw.le
  have hw1 : A/W*(A*W)=A^2 := by rw [mul_left_comm,hW,sq]
  have hb' := mul_le_mul_of_nonneg_left hb hz0
  exact hn.trans (by unfold d A W at *;linarith only [hb',hw1])
end GraphMenus.Trim
