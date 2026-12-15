import PolygonStar.ArcSum
open Real Finset PlanarStar
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1500000

namespace Tour
variable {n : ℕ} (g : Tour n)
def next (i : Fin n) : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ g.pos⟩
def angles (i : Fin n) := g.u i

def coefficients (b x y : ℝ) (j : Fin n) :=
  ∑ i : Fin n,
    ((if i=j then Aterm b x y (g.u i) (g.u (i.val+1))+Bterm x y (g.u i) (g.u (i.val+1))
      else 0) + (if g.next i=j then
      Aterm b x y (g.u i) (g.u (i.val+1))-Bterm x y (g.u i) (g.u (i.val+1))
      else 0))/4

lemma evaluates (b x y : ℝ) (f : ℝ → ℝ) (hf : f (g.u n) = f (g.u 0)) :
    (∑ i, g.coefficients b x y i * f (g.angles i)) = g.total b x y f := by
  have hn (i : Fin n) : f (g.angles (g.next i)) = f (g.u (i.val+1)) := by
    unfold angles next
    simp only
    rcases (show i.val+1 ≤ n from i.isLt).eq_or_lt with h|h
    · rw [h,Nat.mod_self,hf]
    · rw [Nat.mod_eq_of_lt h]
  unfold coefficients total
  simp only [sum_mul]
  rw [sum_comm,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [div_mul_eq_mul_div,add_mul,ite_mul,zero_mul,← sum_div,sum_add_distrib,
    sum_ite_eq,mem_univ,if_true,hn,charge]
  rfl

lemma exist_charges {a : ℝ} (ha : 0 < a) (ha' : a < π/4) (hna : (n:ℝ)*a=π/2)
    (x y m : ℝ) : ∃ (b : ℝ) (q : Fin n → ℝ),
      (∑ i, q i) = m ∧
      (∀ j, ∑ i, q i*chord (g.angles i) (g.angles j) = testAt b x y (g.angles j)) ∧
      (n:ℝ)*tan a*target b x y ≤ 2*∑ i, q i*testAt b x y (g.angles i) := by
  obtain ⟨b,hb⟩ := g.fit_mass x y m
  refine ⟨b,g.coefficients b x y,?_,?_,?_⟩
  · simpa using (g.evaluates b x y (fun _ => 1) rfl).trans hb
  · intro j
    rw [g.evaluates b x y (fun t => chord t (g.angles j)) (by
      rw [g.close];simp only [chord,show g.u 0+2*π-g.angles j = (g.u 0-g.angles j)+2*π
        by ring,show (g.u 0-g.angles j+2*π)/2=(g.u 0-g.angles j)/2+π by ring,sin_add_pi,abs_neg])]
    exact g.reproduces b x y j
  · rw [g.evaluates b x y (testAt b x y) (by simp [g.close,testAt,along])]
    exact g.energy ha ha' hna b x y

end Tour

variable {ι : Type*} [Fintype ι]

lemma negtype (u r : ι → ℝ) (hr : ∑ i, r i = 0) :
    (∑ i, ∑ j, r i*r j*chord (u i) (u j)) ≤ 0 := by
  have h := residual_start u r
  simp only [PlanarStar.residual,zero_mul,sub_zero,mul_sub,sum_sub_distrib,
    ← sum_mul,← mul_sum,hr,mul_zero,zero_sub,sum_neg_distrib,neg_nonneg] at h
  exact h

lemma compare (u p q z : ι → ℝ) (hm : ∑ i, q i = ∑ i, p i)
    (he : ∀ j, ∑ i, q i * chord (u i) (u j) = z j) :
    (∑ i, ∑ j, p i*p j*chord (u i) (u j)) ≤ 2*∑ i, p i*z i - ∑ i, q i*z i := by
  have h := negtype u (fun i => p i-q i) (by rw [sum_sub_distrib,hm,sub_self])
  have h1 (c : ι → ℝ) (i : ι) :
      (∑ j, c i*q j*chord (u i) (u j)) = c i*z i := by
    rw [← he,mul_sum]
    apply sum_congr rfl;intro j _
    rw [chord_comm,mul_assoc]
  have h2 : (∑ i, ∑ j, q i*p j*chord (u i) (u j)) = ∑ i, p i*z i := by
    rw [sum_comm]; apply sum_congr rfl;intro i _
    rw [← h1];apply sum_congr rfl;intro j _
    rw [mul_comm (q j),chord_comm]
  simp only [sub_mul,mul_sub,sum_sub_distrib,h1,h2] at h
  linarith only [h]

end PolygonStar
