import PolygonStar.Stress
import PolygonStar.Small

/-! Upper bound for exactly n equal labels, at an arbitrary comparator. -/
open Real Finset PlanarStar
open scoped RealInnerProductSpace
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 950000
variable {ι : Type} [Fintype ι]

lemma ledger {n : ℕ} (m : ι → ℝ) (x : ι → Plane) (c : ℝ) (ht : ∑ i,m i = 1)
    (he : Critical m x c) (hc' : sharp n ≤ c) :
    ∃ P : Plan ι, P.μ = m ∧ (∀ i, ‖x i‖ • arrow (P.x i)=x i) ∧ c ≤ P.M ∧
      sharp n * (∑ i, P.μ i*(amp (P.f i))^2) ≤
        P.mean (fun i j => bound (P.l i j) (P.f i) (P.f j)) := by
  choose θ hθ using fun i => angle_rep (x i)
  obtain ⟨ν,hp,hn,hv⟩ := he.stress θ hθ
  have hc := zero_lt_one.trans he.excess
  let P : Plan ι := ⟨θ,m,ν,fun i => (he.positive i).le,hp,ht,hn,
      stress_balanced m θ ν hc hv⟩
  have hM : c ≤ P.M := by
    have h₁ := hv (fun i => arrow (θ i))
    simp only [work,row,inner_arrow,sub_self,cos_zero,mul_one,ht,dist_arrow] at h₁
    unfold Plan.M Plan.m Plan.l
    dsimp only [P]
    convert h₁ using 1
    apply sum_congr rfl;intro j _
    congr 1
    apply sum_congr rfl;intro i _
    rw [chord_comm]
  refine ⟨P,rfl,hθ,hM,?_⟩
  let u := fun i => (amp (P.f i))^2 • arrow (θ i)
  have hw : work m θ u = ∑ i, m i*(amp (P.f i))^2 := by
    simp only [work,u,real_inner_smul_right,inner_arrow,sub_self,cos_zero,mul_one]
  have h₁ := hv u
  rw [hw] at h₁
  refine (mul_le_mul_of_nonneg_right hc' (sum_nonneg fun i _ =>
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


lemma exclude {n : ℕ} (hcard : Fintype.card ι = n) (hnum : 2 ≤ n) (m : ι → ℝ) (x : ι → Plane) (c : ℝ)
    (ht : ∑ i,m i = 1) (hu : ∀ i,m i=1/n)
    (he : Critical m x c) (hc' : sharp n < c) : False := by
  obtain ⟨P,hP,_,hM,htest⟩ := ledger m x c ht he hc'.le
  have hp : ∀ i, P.μ i = 1/n := by rw [hP];exact hu
  have hg := hc'.trans_le hM
  by_cases hl : n < 4
  · exact hg.not_ge (short_mean P hp hnum hl)
  exact P.no_gain_sharp hp hcard (le_of_not_gt hl) hg htest

theorem finite_gain {n : ℕ} (hcard : Fintype.card ι = n) (hnum : 2 ≤ n)
    (x : ι → Plane) (y : Plane) :
    ∃ i, (∑ j, ‖x j-x i‖) ≤ sharp n * (∑ j, ‖x j-y‖) := by
  have hn : 0 < n := by omega
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let v := fun i => x i-y
  let m := fun _ : ι => 1/(n:ℝ)
  have hp : 0 < 1/(n:ℝ) := by positivity
  have ht : ∑ i, m i = 1 := by simp [m,hcard,hn.ne']
  by_contra! h
  have hv (i) : sharp n*total m v < row m v i := by
    simp only [total,m,v,row,sub_sub_sub_cancel_right,← mul_sum]
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (h i) hp
  obtain ⟨a,c,he,hc⟩ := select m (fun _ => hp) (sharp_ge_one hnum) v hv
  exact exclude hcard hnum m a c ht (fun _ => rfl) he hc

end PolygonStar
