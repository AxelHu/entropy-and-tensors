import PolygonStar.Optimal
import PolygonStar.Regularity

/-! Passing from angular rigidity to rigidity in the plane.
Subtract the same minimal radius at every label. The residual
configuration then contains the comparison point. -/
open Real Finset PlanarStar
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1050000
variable {ι : Type} [Fintype ι] {n : ℕ}

lemma strict_gain (hn : 3 ≤ n) : 1 < sharp n := by
  rcases eq_or_lt_of_le hn with rfl|h
  · nlinarith only [PolygonStar.three,sharp_ge_one (n:=3) (by decide)]
  exact sharp_large h

def round (P : Plan ι) {n : ℕ} (e : Fin n ≃ ι) (t : ℝ) : Prop :=
  ∀ i, arrow (P.x (e i)) = arrow (t+2*((i.val:ℝ)*(π/n)))

lemma uniform_gram (P : Plan ι) :
    gram chord P.x P.μ = ∑ i,P.μ i*P.m i := by
  simp only [gram,Plan.m,Plan.l,mul_sum,mul_assoc]

lemma cost_eq (P : Plan ι) (hz : P.D + P.Z = 0) :
    gram chord P.x P.μ = P.M := by
  have he (i) : P.m i = P.n i := by
    have hs : P.s i=0 := by nlinarith [P.single_s i,P.D0]
    have hf : P.f i=0 := by nlinarith [P.single_f i]
    rw [P.m_eq,P.n_eq,hs,hf];ring
  rw [uniform_gram,← P.mean_l,P.mean_swap]
  simp only [he,Plan.n]

lemma sorted (P : Plan ι) (hc : Fintype.card ι=n) (hn : 3 ≤ n)
    (hu : ∀ i,P.μ i=1/n) (hg : sharp n ≤ gram chord P.x P.μ) :
    ∃ (e : Fin n ≃ ι) (t : ℝ), round P e t := by
  obtain ⟨hx,hy⟩ := P.mass_zero hu (by omega)
  obtain ⟨g,e,he⟩ := order hc (by omega) P.x hx hy
  have h (i j : Fin n) : chord (g.angles i) (g.angles j) = chord (P.x (e i)) (P.x (e j)) :=
    chord_rep (he i).1 (he i).2 (he j).1 (he j).2
  have hm : ∑ i,P.μ (e i) = 1 := (e.sum_comp _).trans P.tm
  have ht : sharp n ≤ gram chord g.angles (fun i => P.μ (e i)) := by
    simp only [gram,h]
    have hw (j : ι) := e.sum_comp (fun k => P.μ j*P.μ k*chord (P.x j) (P.x k))
    simp_rw [hw,e.sum_comp (fun j => ∑ k, P.μ j*P.μ k*chord (P.x j) (P.x k))]
    exact hg
  refine ⟨e,g.u 0,fun i => ?_⟩
  rw [← g.unique_angles hn _ hm ht i]
  simp only [arrow,ray,Tour.angles,(he i).1,(he i).2]

lemma regular_cost (P : Plan ι) (hn : 0 < n) (hu : ∀ i,P.μ i=1/n)
    {e : Fin n ≃ ι} {t : ℝ} (h : round P e t) (i : ι) :
    P.m i = sharp n := by
  obtain ⟨j,rfl⟩ := e.surjective i
  have he (k : Fin n) : P.l (e j) (e k) = ‖regular n k - regular n j‖ := by
    rw [P.l_comm,Plan.l,← dist_arrow,h,h,regular,regular,dist_arrow,dist_arrow]
    simp [chord]
  unfold Plan.m
  rw [← e.sum_comp (fun k => P.μ k*P.l (e j) k)]
  simp only [hu,he,← mul_sum,regular_length hn,← sharp_cot hn]
  have hp : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem common_radius (P : Plan ι) (x : ι → Plane) (c : ℝ) (hc : 1 < c)
    (hp : ∀ i,0 < P.μ i) (hb : ∀ i,‖x i‖ • arrow (P.x i)=x i)
    (hr : ∀ j,c*total P.μ x ≤ row P.μ x j) (hm : ∀ i,P.m i ≤ c)
    (hne : ∀ i,x i ≠ 0) [Nonempty ι] :
    ∃ r : ℝ, 0 < r ∧ (∀ i,x i = r • arrow (P.x i)) ∧ ∀ i,c=P.m i := by
  obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => ‖x i‖) univ_nonempty
  let r := ‖x k‖
  have h0 : 0 < r := norm_pos_iff.mpr (hne k)
  let v := fun i => r • arrow (P.x i)
  have he (j) : row P.μ v j = r*P.m j := by
    simp only [v,row,← smul_sub,norm_smul,Real.norm_of_nonneg h0.le,dist_arrow,
      Plan.m,mul_sum,mul_left_comm]
    apply sum_congr rfl;intro i _
    rw [Plan.l,chord_comm]
  have hs (i) : ‖(x-v) i‖ = ‖x i‖ - r := by
    change ‖x i - r • arrow (P.x i)‖ = ‖x i‖ - r
    conv_lhs => rw [← hb i,← sub_smul,norm_smul,norm_arrow,mul_one]
    exact Real.norm_of_nonneg (sub_nonneg.mpr (hk i (mem_univ i)))
  have ht : total P.μ (x-v) = total P.μ x - r := by
    simp only [total,hs,mul_sub,sum_sub_distrib,←sum_mul,P.tm,one_mul]
  have hl (j) : c*total P.μ (x-v) ≤ row P.μ (x-v) j := by
    have ha := row_add P.pm (x-v) v j
    rw [sub_add_cancel,he] at ha
    rw [ht]
    linarith only [ha,hr j,mul_le_mul_of_nonneg_left (hm j) h0.le]
  have hx : ∀ i,x i=v i := by
    have h := hl k
    have hv : (x-v) k=0 := sub_eq_zero.mpr (hb k).symm
    simp only [row,hv,sub_zero] at h
    change c*total P.μ (x-v) ≤ total P.μ (x-v) at h
    intro i
    have h₁ : total P.μ (x-v) ≤ 0 := by
      by_contra! hlt
      exact (mul_lt_mul_of_pos_right hc hlt).not_ge (by simpa using h)
    have h₂ : P.μ i * ‖(x-v) i‖ ≤ total P.μ (x-v) :=
      single_le_sum (f:=fun j => P.μ j*‖(x-v) j‖)
        (fun j _ => mul_nonneg (P.pm j) (norm_nonneg _)) (mem_univ i)
    by_contra hne'
    exact (mul_pos (hp i) (norm_pos_iff.mpr (sub_ne_zero.mpr hne'))).not_ge (h₂.trans h₁)
  refine ⟨r,h0,hx,fun j => le_antisymm ?_ (hm j)⟩
  have hf : total P.μ x = r := by
    rw [show x=v from funext hx]
    simp only [total,v,norm_smul,Real.norm_of_nonneg h0.le,norm_arrow,mul_one,← sum_mul,P.tm,one_mul]
  have ha := hr j
  rw [hf,show x=v from funext hx,he,mul_comm c] at ha
  exact le_of_mul_le_mul_left ha h0
end PolygonStar
