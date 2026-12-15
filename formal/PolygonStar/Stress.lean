import PlanarStar.Upper

/-! The same extremal argument as for the dimension-free constant,
but a strict excess over one is all that is required here. -/
open Real Finset Metric PlanarStar
open scoped RealInnerProductSpace
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 950000
variable {ι : Type} [Fintype ι]

structure Critical (m : ι → ℝ) (x : ι → Plane) (c : ℝ) : Prop where
  positive : ∀ i, 0 < m i
  small : total m x ≤ 1
  large : ∀ j, c ≤ row m x j
  best : ∀ y, ∃ j, row m y j ≤ c*total m y
  excess : 1 < c

lemma Critical.nz {m : ι → ℝ} {x : ι → Plane} {c : ℝ} (he : Critical m x c)
    (j : ι) : x j ≠ 0 := by
  intro h
  have e := he.large j
  simp only [row,h,sub_zero] at e
  exact (not_lt.mpr (e.trans he.small)) (he.excess)

lemma select [Nonempty ι] (m : ι → ℝ) (hm : ∀ i,0 < m i)
    {k : ℝ} (hk : 1 ≤ k) (v : ι → Plane) (hv : ∀ i,k*total m v < row m v i) :
    ∃ (x : ι → Plane) (c : ℝ), Critical m x c ∧ k<c := by
  let s : Set (ι → Plane) := {x | total m x ≤ 1}
  let H : (univ : Finset ι).Nonempty := univ_nonempty
  let F := fun x => univ.inf' H (row m x)
  have hc : Continuous F := by
    have he : F = univ.inf' H (fun j x => row m x j) :=
      funext fun x => (Finset.inf'_apply H (fun j y => row m y j) x).symm
    rw [he]; exact Continuous.finset_inf' H fun _ _ => by unfold row;fun_prop
  have hn : s.Nonempty := ⟨0,by simp [s,total]⟩
  obtain ⟨x,hx,ht⟩ := (total_compact hm).exists_isMaxOn hn hc.continuousOn
  have best (y : ι → Plane) : ∃ j, row m y j ≤ F x*total m y := by
    have hp : 0 ≤ total m y := sum_nonneg fun i _ => mul_nonneg (hm i).le (norm_nonneg _)
    rcases eq_or_lt_of_le hp with h|h
    · have hy (i : ι) : y i = 0 := by
        have he : m i*‖y i‖ ≤ total m y := single_le_sum (f:=fun j => m j*‖y j‖)
          (fun j _ => mul_nonneg (hm j).le (norm_nonneg _)) (mem_univ i)
        by_contra ne
        exact (mul_pos (hm i) (norm_pos_iff.mpr ne)).not_ge (he.trans h.ge)
      exact ⟨Classical.arbitrary ι,by simp [row,hy,← h]⟩
    have hs : (total m y)⁻¹ • y ∈ s := by
      show total m _ ≤ 1
      rw [total_scale _ _ (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']
    have hq : F ((total m y)⁻¹ • y) ≤ F x := ht hs
    obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' H (row m ((total m y)⁻¹ • y))
    unfold F at hq
    rw [hj,row_scale _ _ _ (inv_nonneg.mpr h.le),← div_eq_inv_mul,div_le_iff₀ h] at hq
    exact ⟨j,hq⟩
  obtain ⟨j,hj⟩ := best v
  have hv' : 0 ≤ total m v := sum_nonneg fun i _ => mul_nonneg (hm i).le (norm_nonneg _)
  have hF : k < F x := lt_of_mul_lt_mul_right ((hv j).trans_le hj) hv'
  exact ⟨x,F x,⟨hm,hx,fun j => inf'_le _ (mem_univ j),best,hk.trans_lt hF⟩,hF⟩

lemma Critical.variation {m : ι → ℝ} {x : ι → Plane} {c : ℝ} (he : Critical m x c)
    (θ : ι → ℝ) (hθ : ∀ i, ‖x i‖ • arrow (θ i) = x i) (v : ι → Plane) :
    ∃ j, c*work m θ v ≤ row m v j := by
  obtain ⟨j⟩ := (he.best 0).nonempty
  haveI : Nonempty ι := ⟨j⟩
  by_contra! hn
  obtain ⟨j,_,hj⟩ := exists_max_image univ (row m v) univ_nonempty
  let B := ∑ i, m i * (‖v i‖^2/(2*‖x i‖))
  have hp : 0 ≤ B := sum_nonneg fun i _ =>
    mul_nonneg (he.positive i).le (by positivity)
  have hc : 0 < c := zero_lt_one.trans he.excess
  let t := (c*work m θ v - row m v j)/(c*B+1)
  have ht : 0 < t := div_pos (sub_pos.mpr (hn j)) (by positivity)
  have hs : t*(c*B+1)=c*work m θ v-row m v j := div_mul_cancel₀ _ (by positivity)
  have htot : total m (x-t • v) ≤ total m x - t*work m θ v + t^2*B := by
    simp only [total,work,B,mul_sum,← sum_sub_distrib,← sum_add_distrib,Pi.sub_apply,Pi.smul_apply]
    apply sum_le_sum;intro i _
    linarith only [mul_le_mul_of_nonneg_left (norm_variation (he.nz i) (hθ i) (v i) ht)
      (he.positive i).le]
  obtain ⟨k,hk⟩ := he.best (x-t • v)
  have he' := row_add (fun i => (he.positive i).le) (x-t • v) (t • v) k
  rw [sub_add_cancel,row_scale _ _ _ ht.le] at he'
  have hmain := (he.large k).trans (he'.trans (add_le_add
    (hk.trans (mul_le_mul_of_nonneg_left htot hc.le))
    (mul_le_mul_of_nonneg_left (hj k (mem_univ _)) ht.le)))
  linarith only [hmain,mul_le_mul_of_nonneg_left he.small hc.le,
    congrArg (fun u => t*u) hs,sq_pos_of_pos ht]

lemma Critical.stress {m : ι → ℝ} {x : ι → Plane} {c : ℝ} (he : Critical m x c)
    (θ : ι → ℝ) (hθ : ∀ i, ‖x i‖ • arrow (θ i) = x i) :
    ∃ ν : ι → ℝ, (∀ i,0 ≤ ν i) ∧ (∑ i,ν i)=1 ∧
      ∀ v, c*work m θ v ≤ ∑ j, ν j*row m v j := by
  let R := fun v j => row m v j-c*work m θ v
  have hz : R 0 = 0 := by ext;simp [R,row,work]
  have hc (v w : ι → Plane) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (_ : a+b=1) (i) :
      R (a • v+b • w) i ≤ a*R v i + b*R w i := by
    have hh := row_add (fun i => (he.positive i).le) (a • v) (b • w) i
    rw [row_scale _ _ _ ha,row_scale _ _ _ hb] at hh
    unfold R; rw [work_linear]; linarith
  obtain ⟨ν,hp,ht,hv⟩ := alternative R hz hc (fun v => by
    obtain ⟨j,hj⟩ := he.variation θ hθ v
    exact ⟨j,sub_nonneg.mpr hj⟩)
  refine ⟨ν,hp,ht,fun v => ?_⟩
  have hh := hv v
  simp only [R,mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul,sub_nonneg] at hh
  exact hh

end PolygonStar
