import PlanarStar.Profile

open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι]

namespace Plan
variable (P : Plan ι)
def mean (v : ι → ι → ℝ) := ∑ j, P.ν j*(∑ i, P.μ i*v i j)
lemma mean_mono {v w : ι → ι → ℝ} (h : ∀ i j, v i j ≤ w i j) : P.mean v ≤ P.mean w :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i j) (P.pm i)) (P.pn j)

lemma mean_swap (v : ι → ι → ℝ) : P.mean v = ∑ i,P.μ i*(∑ j,P.ν j*v i j) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

lemma mean_const (r : ℝ) : P.mean (fun _ _ => r) = r := by
  simp only [mean,← sum_mul,P.tm,P.tn,one_mul]
lemma mean_left (f : ι → ℝ) :
    P.mean (fun i _ => f i) = ∑ i,P.μ i*f i := by
  unfold mean;rw [← sum_mul,P.tn,one_mul]
lemma mean_right (f : ι → ℝ) :
    P.mean (fun _ j => f j) = ∑ j,P.ν j*f j := by
  simp only [mean,← sum_mul,P.tm,one_mul]
lemma mean_add (v w : ι → ι → ℝ) :
    P.mean (fun i j => v i j+w i j) = P.mean v+P.mean w := by
  simp only [mean,mul_add,sum_add_distrib]
lemma mean_sub (v w : ι → ι → ℝ) :
    P.mean (fun i j => v i j-w i j) = P.mean v-P.mean w := by
  simp only [mean,mul_sub,sum_sub_distrib]
lemma mean_mul (r : ℝ) (v : ι → ι → ℝ) :
    P.mean (fun i j => r*v i j) = r*P.mean v := by
  simp only [mean,mul_sum,mul_left_comm]

lemma mean_l : P.mean P.l = P.M := by
  unfold mean M m
  apply sum_congr rfl;intro j _
  congr 1
  apply sum_congr rfl;intro i _
  rw [P.l_comm]

lemma mean_strip (g : ι → ℝ) :
    P.mean (fun i j => P.l i j * (g i+g j)) =
    P.mean (fun i j => P.n i*g i + P.m j*g j) := by
  simp only [mul_add,mean_add]
  apply congrArg₂ (·+·)
  · rw [mean_swap,mean_left]
    simp only [n,sum_mul,mul_assoc]
  · rw [mean_right]
    unfold mean m
    simp only [sum_mul,mul_assoc]
    apply sum_congr rfl;intro j _
    congr 1
    apply sum_congr rfl; intro i _
    rw [P.l_comm]

lemma mean_coupon : P.mean (fun i j => test P.x P.a P.z (P.x i) (P.x j)) ≥ 0 :=
  sum_nonneg fun j _ => mul_nonneg (P.pn j)
    (test_balanced P.x P.μ P.a P.z (P.x j) P.pm P.hb)

lemma moment : C* (∑ i,P.a i*P.s i) = -(3/2)*P.Z := by
  have hm (k) : ∑ i, P.μ i*ray (P.x i) k = 0 := by
    fin_cases k
    · exact P.hb.1
    · exact P.hb.2
  have he : (∑ i,P.a i*P.s i) = ∑ k, (∑ i,P.ν i*ray (P.x i) k)*P.z k := by
    simp only [s,dot,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,a,sub_mul,sum_sub_distrib,hm,zero_mul,sub_zero]
  rw [he,Z,normSq,mul_sum,mul_sum]
  apply sum_congr rfl;intro k _
  unfold z;ring

lemma mean_tilt : P.mean (fun i j => C*(P.f i-P.f j)) = -(C*P.D+P.Z) := by
  rw [mean_mul,P.mean_sub (fun i _ => P.f i) (fun _ j => P.f j),mean_left,mean_right]
  have he : (∑ i, P.ν i*P.f i) - (∑ i, P.μ i*P.f i) =
      P.D - 2/3*(∑ i,P.a i*P.s i) := by
    simp only [D,gram_potential,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro i _
    unfold f field s a
    ring
  linarith [congrArg (fun t : ℝ => C*t) he,P.moment]

end Plan
end PlanarStar
