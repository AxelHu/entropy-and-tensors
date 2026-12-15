import PolygonStar.Jump
import PolygonStar.Energy

open Real Finset PolygonStar
noncomputable section
namespace PlanarStar.Plan
set_option maxHeartbeats 1250000
variable {ι : Type} [Fintype ι] (P : Plan ι)

lemma b_moments : ∑ i,P.b i = -2 ∧
    ∑ i,P.b i*cos (P.x i) = modulator*P.z 0 ∧
    ∑ i,P.b i*sin (P.x i) = modulator*P.z 1 := by
  have hc := C_pos
  simp only [b,z,modulator,ray,Matrix.cons_val_zero,Matrix.cons_val_one,
    neg_mul,add_mul,sum_neg_distrib,sum_add_distrib,P.tn,P.tm,P.hb.1,P.hb.2]
  refine ⟨by norm_num,?_,?_⟩ <;> field_simp <;> ring

variable {n : ℕ} (hc : Fintype.card ι = n) (hn : 3 ≤ n)
    (hx : ∑ k,cos (P.x k)=0) (hy : ∑ k,sin (P.x k)=0)
include hc hn hx hy

lemma sharper (i j : ι) :
    gap n * P.loss i j ≤ P.U+(4/5)*(P.f i*P.p i+P.f j*P.p j)+(4/25)*
      (((P.f i)^2+(P.f j)^2)*(H-28/33)+2*P.f i*P.f j*G (P.x j) (P.x i)) := by
  classical
  let r := 2/5*P.f i
  let s := 2/5*P.f j
  have hp := signed_kernel hc hn P.x (P.b+impulse i j r s) hx hy
  obtain ⟨he,h₁,h₂⟩ := P.b_moments
  rw [impulse_total,he,add_assoc,impulse_moment i j r s P.b (fun i => cos (P.x i)),
    impulse_moment i j r s P.b (fun i => sin (P.x i)),h₁,h₂,gram_expand,impulse_sum] at hp
  refine hp.trans ?_
  have hb := impulse_bound P.x i j r s
  unfold r s at hb ⊢
  unfold U p
  linarith only [hb]

lemma improved (i j : ι) :
    (5/2)*(bound (P.l i j) (P.f i) (P.f j) - sharp n * (amp (P.f i))^2) +
      test P.x P.a P.z (P.x i) (P.x j) + P.strip i j ≤
      account P.D P.Z P.U (P.l i j) + C*(P.f i-P.f j) +
        gap n*((P.f j-P.f i)+(3/4*P.D+6/5*P.Z)) := by
  have hy₀ := P.sharper hc hn hx hy i j
  have h := estimator P.D P.Z (P.U-gap n*P.loss i j) (P.l i j)
      (G (P.x j) (P.x i)) (P.f i) (P.f j) (P.p i) (P.p j) (P.s i) (P.s j)
      (by linarith only [hy₀])
  have ht := mul_le_mul_of_nonneg_left (P.loss_bound i j) (gap_nn hn)
  rw [strip,P.m_eq,P.n_eq]
  change (5/2)*(bound (P.l i j) (P.f i) (P.f j) - sharp n * (amp (P.f i))^2) +
      bill P.D P.Z (chord (P.x j) (P.x i)) (G (P.x j) (P.x i))
        (P.f i) (P.f j) (P.s i) (P.s j) + _ ≤ _
  rw [show chord (P.x j) (P.x i) = P.l i j from P.l_comm j i]
  unfold gap account at h ⊢
  unfold gap at ht
  linarith only [h,ht]

end PlanarStar.Plan
