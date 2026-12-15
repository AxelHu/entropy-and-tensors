import PlanarStar.Balanced

/-! Two probability distributions, of which the first has zero barycentre. -/
open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 950000
variable {ι : Type} [Fintype ι]

structure Plan (ι : Type) [Fintype ι] where
  x : ι → ℝ
  μ : ι → ℝ
  ν : ι → ℝ
  pm : ∀ i, 0 ≤ μ i
  pn : ∀ i, 0 ≤ ν i
  tm : (∑ i, μ i) = 1
  tn : (∑ i, ν i) = 1
  hb : Balanced x μ

namespace Plan
variable (P : Plan ι)
def a (i : ι) := P.ν i-P.μ i
def b (i : ι) := -(P.ν i+P.μ i)
def D := gram K P.x P.a
def U := gram K P.x P.b
def z : Vec 2 := fun k => -(2*C/3)*(∑ i, P.ν i*ray (P.x i) k)
def Z := normSq P.z
def s (i : ι) := dot P.z (P.x i)
def p (i : ι) := potential P.x P.b (P.x i)
def g (i : ι) := potential P.x P.a (P.x i)
def f (i : ι) := field P.x P.a P.z (P.x i)
def l (i j : ι) := chord (P.x i) (P.x j)
def m (i : ι) := ∑ j, P.μ j*P.l i j
def n (i : ι) := ∑ j, P.ν j*P.l i j
def M := ∑ j, P.ν j*P.m j

lemma D0 : 0 ≤ P.D := gram_K_nonneg _ _
lemma U0 : 0 ≤ P.U := gram_K_nonneg _ _
lemma Z0 : 0 ≤ P.Z := by unfold Z;rw [normSq_eq];positivity
lemma l_comm (i j) : P.l i j = P.l j i := chord_comm _ _

lemma eval_cos (i : ι) : P.s i = -(2*C/3)*(∑ j, P.ν j*cos (P.x i-P.x j)) := by
  rw [s,dot_eq]
  simp only [z,ray,Matrix.cons_val_zero,Matrix.cons_val_one,cos_sub,mul_add,sum_add_distrib]
  simp only [mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl;intro j _
  ring

lemma muK (i : ι) : potential P.x P.μ (P.x i) = C-P.m i := by
  have h (j) : P.μ j*K (P.x i) (P.x j) =
      P.μ j*C - P.μ j*P.l i j - 2*C/3*(P.μ j*cos (P.x j-P.x i)) := by
    unfold K l;rw [cos_sub,cos_sub];ring
  simp only [potential,h,sum_sub_distrib,← sum_mul,←mul_sum,P.tm,(P.hb.translate (P.x i)).1,
    mul_zero,one_mul,sub_zero,m]

lemma nuK (i : ι) : potential P.x P.ν (P.x i) = C-P.n i+P.s i := by
  have h (j) : P.ν j*K (P.x i) (P.x j) =
      P.ν j*C - P.ν j*P.l i j + -(2*C/3)*(P.ν j*cos (P.x i-P.x j)) := by
    unfold K l;ring
  simp only [potential,h,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
    P.tn,one_mul,n,eval_cos]

lemma m_eq (i : ι) : P.m i = C+(P.p i+P.f i+(2/3)*P.s i)/2 := by
  have h := P.muK i
  simp only [p,f,field,show dot P.z (P.x i)=P.s i from rfl,potential,a,b,
    neg_mul,sub_mul,add_mul,sum_neg_distrib,sum_sub_distrib,sum_add_distrib] at h ⊢
  linarith

lemma n_eq (i : ι) : P.n i = C+(P.p i-P.f i)/2+(2/3)*P.s i := by
  have h := P.nuK i
  simp only [p,f,field,show dot P.z (P.x i)=P.s i from rfl,potential,a,b,
    neg_mul,sub_mul,add_mul,sum_neg_distrib,sum_sub_distrib,sum_add_distrib] at h ⊢
  linarith

lemma mass_gap : 4*(P.M-C) = P.D-P.U := by
  have hr : (∑ i, ∑ j, P.ν i*P.μ j*K (P.x i) (P.x j)) = C-P.M := by
    have he := calc
      (∑ i,P.ν i*potential P.x P.μ (P.x i)) = ∑ i,P.ν i*(C-P.m i) := by
        simp only [P.muK]
      _ = C-P.M := by simp only [mul_sub,sum_sub_distrib,← sum_mul,P.tn,one_mul,M]
    simpa only [potential,mul_sum,mul_assoc] using he
  have hr' : (∑ i, ∑ j, P.μ i*P.ν j*K (P.x i) (P.x j)) = C-P.M := by
    rw [← hr,sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [K_comm,mul_comm (P.μ j)]
  have hm : P.D-P.U = -2*(∑ i, ∑ j, P.ν i*P.μ j*K (P.x i) (P.x j)) -
      2*(∑ i, ∑ j, P.μ i*P.ν j*K (P.x i) (P.x j)) := by
    simp only [D,U,a,b,gram,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  linarith

end Plan
end PlanarStar
