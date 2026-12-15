import PolygonStar.ContactPSD
import PolygonStar.Chart

/-! Evaluate the contact certificate using five real unknowns. -/
noncomputable section
namespace PolygonStar.Contact
open PlanarStar Finset Margins
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

def testRow (p : Site) (v : Fin 5 → ℝ) (X : ℕ → Poly) :=
  ∑ i : Fin 5, (X i).real p * v i

def score (p : Site) (v : Fin 5 → ℝ) (M : ℕ → ℕ → Poly) :=
  ∑ i : Fin 5, ∑ j : Fin 5, (M i j).real p * v i * v j

variable (p : Site) (v : Fin 5 → ℝ)
private lemma score_add (M N : ℕ → ℕ → Poly) :
    score p v (fun i j => M i j + N i j) = score p v M + score p v N := by
  simp only [score,Poly.real_add,add_mul,sum_add_distrib]

private lemma score_sub (M N : ℕ → ℕ → Poly) :
    score p v (fun i j => M i j - N i j) = score p v M - score p v N := by
  simp only [score,Poly.real_sub,sub_mul,sum_sub_distrib]

private lemma score_scale (a : Poly) (M : ℕ → ℕ → Poly) :
    score p v (fun i j => a * M i j) = a.real p * score p v M := by
  simp only [score,Poly.real_mul,mul_sum,mul_assoc]

private lemma score_scale' (a : Poly) (M : ℕ → ℕ → Poly) :
    score p v (fun i j => M i j * a) = score p v M * a.real p := by
  simp only [score,Poly.real_mul,sum_mul]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

private lemma score_diag (X : ℕ → Poly) :
    score p v (fun i j => diag i j X) = testRow p v X ^ 2 := by
  simp only [score,diag,Poly.real_mul,testRow,pow_two,sum_mul,mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

private lemma score_bil (X Y : ℕ → Poly) :
    score p v (fun i j => bil i j X Y) = 2*testRow p v X*testRow p v Y := by
  rw [mul_assoc, two_mul]
  rw [show (fun i j => bil i j X Y) = fun i j => X i*Y j + X j*Y i from rfl,score_add]
  congr 1
  · rw [mul_comm]
    simp only [score,Poly.real_mul,testRow,sum_mul,mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  · simp only [score,Poly.real_mul,testRow,sum_mul,mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring

def feeExtra (w r e a H T y F : ℝ) : ℝ :=
  w*(e*(0-443*H^2-(2640*r*e+a)*(2*H*F)+
    4400*1320*(2*H*y))-10560*r*T^2)

private lemma score_boost (w r e a : Poly) (H T y : ℕ → Poly) :
    score p v (fun i j => boost i j w r e a H T y) =
      feeExtra (w.real p) (r.real p) (e.real p) (a.real p)
        (testRow p v H) (testRow p v T) (testRow p v y) (testRow p v F) := by
  have hz : score p v (fun _ _ => 0) = 0 := by simp [score]
  unfold boost feeExtra
  simp only [score_scale,score_sub,score_add,hz,score_bil,score_diag]
  simp

lemma lin_eq (x y : Poly) :
    testRow p v (lin x y) = x.real p*v 3 + y.real p*v 4 := by
  norm_num [testRow,lin,Fin.sum_univ_succ]; rfl

lemma row_eq (a b c : Poly) (X : ℕ → Poly)
    (hx : ∀ i, i<3 → X i = 0) :
    testRow p v (row a b c X) =
      a.real p*v 0 + b.real p*v 1 + c.real p*v 2 - 880*testRow p v X := by
  norm_num [testRow,row,Fin.sum_univ_succ,hx 0 (by decide),hx 1 (by decide),hx 2 (by decide)]
  ring

def mainPart (v : Fin 5 → ℝ) (F H L X Y Z : ℝ) :=
  v 0*(F+880*X)+v 1*(H+880*Y)+v 2*(L+880*Z)

private lemma score_body :
    score p v body = 1320*A.real p * mainPart v (testRow p v F) (testRow p v H)
      (testRow p v L) (testRow p v X) (testRow p v Y) (testRow p v Z)
      + 1320^2*B.real p*((v 3)^2+(v 4)^2) := by
  norm_num [score,body,Fin.sum_univ_succ,mainPart,testRow,F,H,L,row,X,Y,Z,lin]
  rw [show (2:Fin 3).succ.succ = (4:Fin 5) from rfl,show (2:Fin 4).succ = (3:Fin 5) from rfl]
  ring

def quadratic (v : Fin 5 → ℝ) (A B h o b w r s e f a₁ a₂ F H L X Y Z : ℝ) :=
  (1320*A*mainPart v F H L X Y Z + 1320^2*B*((v 3)^2+(v 4)^2)
    +(6037*h-1569*o)*F^2+2200*1320*(h+2*o)*(2*F*X))*r^2*s^2*e*f
  + s^2*f*feeExtra b r e a₁ H (H-r^2*F) Y F
  + r^2*e*feeExtra w s f a₂ L (L-s^2*F) Z F

lemma evaluate :
    score p v coeff =
      quadratic v (A.real p) (B.real p) (h.real p) (o.real p) (b.real p)
        (w.real p) (r.real p) (s.real p) (e.real p) (f.real p) (a₁.real p)
        (a₂.real p) (testRow p v F) (testRow p v H) (testRow p v L)
        (testRow p v X) (testRow p v Y) (testRow p v Z) := by
  have ht : testRow p v T = testRow p v H-(r.real p)^2*testRow p v F := by
    simp only [testRow,T,Poly.real_sub,Poly.real_mul,real_sq,sub_mul,sum_sub_distrib,
      mul_assoc,mul_sum]
  have hr : testRow p v R = testRow p v L-(s.real p)^2*testRow p v F := by
    simp only [testRow,R,Poly.real_sub,Poly.real_mul,real_sq,sub_mul,sum_sub_distrib,
      mul_assoc,mul_sum]
  unfold coeff quadratic
  simp only [score_add,score_scale,score_scale',score_boost,score_bil,score_diag,score_body,ht,hr]
  simp [real_sq]

end PolygonStar.Contact
