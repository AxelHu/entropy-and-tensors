import PlanarStar.Variation
import PlanarStar.Bonus
import StarRatio.Selector

open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 950000
variable {ι : Type} [Fintype ι]
open StarRatio (cost)

lemma stress_balanced (m θ ν : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c*work m θ v ≤ ∑ j, ν j*row m v j) :
    Balanced θ m := by
  have hb (v : Plane) : ∑ i, m i * ⟪arrow (θ i),v⟫ = 0 := by
    have h₁ := h (fun _ => v)
    have h₂ := h (fun _ => -v)
    simp [work,row] at h₁ h₂
    exact (mul_eq_zero.mp (le_antisymm h₁ (by linarith))).resolve_left hc.ne'
  constructor
  · simpa [coords,arrow,ray] using hb (WithLp.toLp 2 ![(1:ℝ),0])
  · simpa [coords,arrow,ray] using hb (WithLp.toLp 2 ![(0:ℝ),1])

lemma no_extremal (m : ι → ℝ) (x : ι → Plane) (c : ℝ)
    (ht : ∑ i,m i = 1) (he : Extremal m x c) (hc' : penalized m < c) : False := by
  choose θ hθ using fun i => angle_rep (x i)
  obtain ⟨ν,hp,hn,hv⟩ := he.stress θ hθ
  have hc := (show (0:ℝ) < L by norm_num [L]).trans he.excess
  let P : Plan ι := ⟨θ,m,ν,fun i => (he.positive i).le,hp,ht,hn,
      stress_balanced m θ ν hc hv⟩
  have hM : penalized P.μ < P.M := by
    have h₁ := hv (fun i => arrow (θ i))
    simp only [work,row,inner_arrow,sub_self,cos_zero,mul_one,ht,dist_arrow] at h₁
    apply hc'.trans_le
    unfold Plan.M Plan.m Plan.l
    dsimp only [P]
    convert h₁ using 1
    apply sum_congr rfl;intro j _
    congr 1
    apply sum_congr rfl;intro i _
    rw [chord_comm]
  apply P.no_gain hM
  let u := fun i => (amp (P.f i))^2 • arrow (θ i)
  have hw : work m θ u = ∑ i, m i*(amp (P.f i))^2 := by
    simp only [work,u,real_inner_smul_right,inner_arrow,sub_self,cos_zero,mul_one]
  have h₁ := hv u
  rw [hw] at h₁
  refine (mul_le_mul_of_nonneg_right hc'.le (sum_nonneg fun i _ =>
    mul_nonneg (P.pm i) (sq_nonneg _))).trans (h₁.trans ?_)
  apply sum_le_sum;intro j _
  apply mul_le_mul_of_nonneg_left _ (hp j)
  apply sum_le_sum;intro i _
  apply mul_le_mul_of_nonneg_left _ (P.pm i)
  apply chord_bound
  intro hl
  obtain ⟨M,hM'⟩ := field_diff θ P.a P.z
  have h₂ := hM' (θ i) (θ j)
  rw [hl,mul_zero,abs_nonpos_iff,sub_eq_zero] at h₂
  exact h₂

lemma normal_gain [Nonempty ι] (m : ι → ℝ) (v : ι → Plane)
    (hm : ∀ i,0 < m i) (ht : ∑ i,m i=1) :
    ∃ i, row m v i ≤ penalized m*total m v := by
  by_contra! hn
  obtain ⟨x,c,he,hc⟩ := find_max m hm (penalized_large (fun i => (hm i).le) ht) v hn
  exact no_extremal m x c ht he hc

theorem plane_gain [Nonempty ι] (x : ι → Plane) (m : ι → ℝ)
    (y : Plane) (hm : ∀ i,0 < m i) :
    ∃ i, cost x m (x i) ≤ penalized (fun i => (∑ j,m j)⁻¹*m i) * cost x m y := by
  have hs := sum_pos (s:=univ) (fun i _ => hm i) univ_nonempty
  let d := (∑ i, m i)⁻¹
  have hd : 0 < d := inv_pos.mpr hs
  obtain ⟨i,hi⟩ := normal_gain (fun i => d*m i) (fun i => x i-y)
    (fun i => mul_pos hd (hm i)) (by rw [← mul_sum];exact inv_mul_cancel₀ hs.ne')
  refine ⟨i,le_of_mul_le_mul_left ?_ hd⟩
  simp only [row,total,sub_sub_sub_cancel_right,mul_assoc,←mul_sum] at hi
  rw [mul_left_comm]
  exact hi

theorem plane_upper [Nonempty ι] (x : ι → Plane) (m : ι → ℝ)
    (y : Plane) (hm : ∀ i,0 < m i) :
    ∃ i, cost x m (x i) ≤ C * cost x m y := by
  obtain ⟨j,hj⟩ := plane_gain x m y hm
  exact ⟨j,hj.trans (mul_le_mul_of_nonneg_right (sub_le_self C (deficit_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (hm i).le (norm_nonneg _)))⟩

end PlanarStar
