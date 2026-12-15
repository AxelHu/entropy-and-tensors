import PlanarStar.Extremal
import PlanarStar.Separation

/-! Variations at an extremal configuration produce the second
probability measure without differentiating any interpoint distance. -/
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 920000
variable {ι : Type} [Fintype ι]

def work (m θ : ι → ℝ) (v : ι → Plane) := ∑ i, m i*⟪arrow (θ i),v i⟫

lemma norm_variation {x : Plane} {u : ℝ} (hx : x ≠ 0)
    (hu : ‖x‖ • arrow u = x) (v : Plane) {t : ℝ} (ht : 0 < t) :
    ‖x-t • v‖ ≤ ‖x‖ - t*⟪arrow u,v⟫ + t^2 * (‖v‖^2/(2*‖x‖)) := by
  have he : ⟪x,v⟫ = ‖x‖*⟪arrow u,v⟫ := by
    rw [← real_inner_smul_left,hu]
  have h := sq_nonneg (‖x-t • v‖ - ‖x‖)
  rw [sub_sq,norm_sub_sq_real,real_inner_smul_right,he,norm_smul,Real.norm_of_nonneg ht.le] at h
  have h₁ := norm_pos_iff.mpr hx
  rw [← mul_div_assoc,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith

lemma Extremal.variation {m : ι → ℝ} {x : ι → Plane} {c : ℝ} (he : Extremal m x c)
    (θ : ι → ℝ) (hθ : ∀ i, ‖x i‖ • arrow (θ i) = x i) (v : ι → Plane) :
    ∃ j, c*work m θ v ≤ row m v j := by
  obtain ⟨j⟩ := (he.best 0).nonempty
  haveI : Nonempty ι := ⟨j⟩
  by_contra! hn
  obtain ⟨j,_,hj⟩ := exists_max_image univ (row m v) univ_nonempty
  let B := ∑ i, m i * (‖v i‖^2/(2*‖x i‖))
  have hp : 0 ≤ B := sum_nonneg fun i _ =>
    mul_nonneg (he.positive i).le (by positivity)
  have hc : 0 < c := (show (0:ℝ) < L by norm_num [L]).trans he.excess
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

lemma work_linear (m θ : ι → ℝ) (v w : ι → Plane) (a b : ℝ) :
    work m θ (a • v+b • w) = a*work m θ v+b*work m θ w := by
  simp only [work,Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,
    mul_add,sum_add_distrib,mul_sum,mul_left_comm]

lemma Extremal.stress {m : ι → ℝ} {x : ι → Plane} {c : ℝ} (he : Extremal m x c)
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

end PlanarStar
