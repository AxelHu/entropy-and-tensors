import PolygonStar.Signed
import PlanarStar.Estimate

/-! At the two labels under examination add signed impulses before
applying the balanced kernel bound. The labels need not differ. -/
noncomputable section
namespace PolygonStar
open Real PlanarStar Finset
set_option maxHeartbeats 1300000
variable {ι : Type} [Fintype ι]

def impulse [DecidableEq ι] (i j : ι) (r s : ℝ) (k : ι) :=
  (if k=i then r else 0) + (if k=j then s else 0)

variable [DecidableEq ι]
lemma impulse_sum (i j : ι) (r s : ℝ) (v : ι → ℝ) :
    ∑ k, impulse i j r s k*v k = r*v i+s*v j := by
  simp [impulse,add_mul,ite_mul,sum_add_distrib]

lemma impulse_total (i j : ι) (r s : ℝ) (b : ι → ℝ) :
    ∑ k, (b+impulse i j r s) k = ∑ k, b k + r + s := by
  simp [impulse,sum_add_distrib,add_assoc]

lemma impulse_moment (i j : ι) (r s : ℝ) (b v : ι → ℝ) :
    ∑ k, (b+impulse i j r s) k * v k = (∑ k, b k*v k) + (r*v i+s*v j) := by
  simp only [Pi.add_apply,add_mul,sum_add_distrib,impulse_sum]

omit [DecidableEq ι] in
lemma gram_expand (x a b : ι → ℝ) :
    gram K x (a+b) = gram K x a + 2*(∑ i,b i*potential x a (x i)) + gram K x b := by
  have he : (∑ i, ∑ j,a i*b j*K (x i) (x j)) =
      ∑ i,∑ j,b i*a j*K (x i) (x j) := by
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro i _
    rw [K_comm,mul_comm (a i)]
  rw [two_mul]
  simp only [gram,potential,Pi.add_apply,add_mul,mul_add,sum_add_distrib,mul_sum,←mul_assoc,he]
  ring

lemma impulse_bound (x : ι → ℝ) (i j : ι) (r s : ℝ) :
    gram K x (impulse i j r s) ≤ (r^2+s^2)*(H-28/33)+2*r*s*G (x j) (x i) := by
  have he (i' j' i : ι) :
      potential x (impulse i' j' r s) (x i) =
       r*K (x i) (x i')+s*K (x i) (x j') := by
    exact impulse_sum _ _ _ _ (fun k => K (x i) (x k))
  have ht := gram_K_le_G ![x i,x j] ![r,s]
  have hd (u) : G u u = H-28/33 := by simp [G]
  rw [gram_potential,impulse_sum,he,he]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,gram,
      Matrix.cons_val_zero,Matrix.cons_val_succ,hd,G_comm (x i) (x j)] at ht
  linarith only [ht]

end PolygonStar
