import PlanarStar.Mean

/-! Moving a copy of the distribution to expose the diagonal cusp.
This gives an explicit quadratic finite-support gap. -/
open Real Finset
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 900000
variable {ι : Type} [Fintype ι]

def concentration (m : ι → ℝ) := ∑ i,(m i)^2
def shiftedCost (x m : ι → ℝ) (t : ℝ) :=
  ∑ i,m i*(∑ j,m j*chord (x i+2*t) (x j))

lemma concentration_le {m : ι → ℝ} (hp : ∀ i,0 ≤ m i) (ht : ∑ i,m i=1) :
    concentration m ≤ 1 := by
  apply le_trans (b:=∑ i,m i) _ ht.le
  apply sum_le_sum;intro i _
  rw [sq]
  exact mul_le_of_le_one_right (hp i)
    ((single_le_sum (f:=m) (fun j _ => hp j) (mem_univ i)).trans ht.le)

lemma shift_lower (x m : ι → ℝ) (hp : ∀ i,0 ≤ m i) (t : ℝ) :
    cos t * shiftedCost x m 0 + 2*sin t*concentration m ≤ shiftedCost x m t := by
  classical
  have he (u v : ℝ) : 2*cos t*chord u v ≤ chord (u+2*t) v + chord (v+2*t) u := by
    let b := (u-v)/2
    rw [chord,chord,chord,show (u+2*t-v)/2=b+t by unfold b;ring,
      show (v+2*t-u)/2=-(b-t) by unfold b;ring,sin_neg,abs_neg]
    have hg := abs_add_le (sin (b+t)) (sin (b-t))
    rw [show sin (b+t)+sin (b-t)=2*cos t*sin b from by rw [sin_add,sin_sub];ring,
      abs_mul] at hg
    nlinarith only [hg,mul_le_mul_of_nonneg_right (le_abs_self (2*cos t)) (abs_nonneg (sin b))]
  have h₁ (i j : ι) :
      2*cos t*chord (x i) (x j) + (if i=j then 4*sin t else 0) ≤
      chord (x i+2*t) (x j)+chord (x j+2*t) (x i) := by
    by_cases h : i=j
    · subst j
      rw [chord_self,if_pos rfl,chord,show (x i+2*t-x i)/2=t by ring]
      linarith [le_abs_self (sin t)]
    rw [if_neg h,add_zero]
    exact he _ _
  have h₂ (i : ι) :
      2*cos t*(∑ j,m j*chord (x i) (x j)) + 4*sin t*m i ≤
      (∑ j,m j*chord (x i+2*t) (x j))+(∑ j,m j*chord (x j+2*t) (x i)) := by
    have hz := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (h₁ i j) (hp j)
    simpa [mul_add,sum_add_distrib,mul_sum,mul_left_comm,mul_comm (m i)] using hz
  have h₃ (i : ι) :
      2*cos t*(m i*(∑ j,m j*chord (x i) (x j))) + 4*sin t*(m i)^2 ≤
      m i*(∑ j,m j*chord (x i+2*t) (x j))+m i*(∑ j,m j*chord (x j+2*t) (x i)) := by
    linarith only [mul_le_mul_of_nonneg_left (h₂ i) (hp i)]
  have h₄ := sum_le_sum (s:=univ) fun i _ => h₃ i
  simp only [sum_add_distrib,← mul_sum] at h₄
  have hr : (∑ i,m i*(∑ j,m j*chord (x j+2*t) (x i))) = shiftedCost x m t := by
    simp only [shiftedCost,mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  rw [hr] at h₄
  simp only [shiftedCost,concentration,mul_zero,add_zero] at h₄ ⊢
  linarith

lemma shift_compare (x m : ι → ℝ) (hb : Balanced x m) (ht : ∑ i,m i=1) (t : ℝ) :
    (∑ i,m i * potential x m (x i+2*t)) = C - shiftedCost x m t := by
  have he (u : ℝ) : potential x m u = C - ∑ j,m j*chord u (x j) := by
    have h (j) : m j*K u (x j) =
        m j*C - m j*chord u (x j) - 2*C/3*(m j*cos (x j-u)) := by
      unfold K;rw [cos_sub,cos_sub];ring
    simp only [potential,h,sum_sub_distrib,← sum_mul,←mul_sum,ht,(hb.translate u).1,
      mul_zero,one_mul,sub_zero]
  simp only [he,mul_sub,sum_sub_distrib,←sum_mul,ht,one_mul,shiftedCost]

lemma shift_upper (x m : ι → ℝ) (hb : Balanced x m) (ht : ∑ i,m i=1) (t : ℝ) :
    shiftedCost x m t ≤ C + gram K x m := by
  have h := joint_K x m (fun i => x i+2*t) (-m)
  have he : gram K (fun i => x i+2*t) (-m) = gram K x m := by
    simp only [gram,K,chord,Pi.neg_apply,neg_mul_neg,add_sub_add_right_eq_sub]
  rw [he] at h
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,shift_compare x m hb ht] at h
  linarith

end PlanarStar
