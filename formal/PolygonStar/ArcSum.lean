import PolygonStar.Tour
import PolygonStar.CostArc
import PolygonStar.Reproduction

open Real Finset PlanarStar
noncomputable section
namespace PolygonStar.Tour
set_option maxHeartbeats 1200000
variable {n : ℕ} (g : Tour n)

def total (b x y : ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ range n, charge b x y (g.u i) (g.u (i+1)) f

lemma fit_mass (x y m : ℝ) : ∃ b, g.total b x y (fun _ => 1) = m := by
  let c := g.total 0 x y (fun _ => 1)
  let d := ∑ i ∈ range n, tan (turn (g.u i) (g.u (i+1)))
  have hd : 0 < d := g.slopes
  have he (b : ℝ) : g.total b x y (fun _ => 1) = c + b*d/2 := by
    unfold c total d
    rw [mul_sum,sum_div,← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [fixed_charge,fixed_charge]
    unfold Aterm;ring
  refine ⟨2*(m-c)/d,?_⟩
  rw [he]
  field_simp
  ring

lemma energy {a : ℝ} (ha : 0 < a) (ha' : a < π/4) (hna : (n:ℝ)*a=π/2)
    (b x y : ℝ) :
    (n:ℝ)*tan a*target b x y ≤ 2*g.total b x y (testAt b x y) := by
  let r := reward b x y (tan a)
  let p := primitive b x y (tan a)
  have hr : ∑ i ∈ range n, r (g.u i) = 0 := by
    simp only [r,reward,along,← mul_sum,sum_add_distrib,g.xc,g.ys,mul_zero,add_zero]
  have hs : ∑ i ∈ range n, r (g.u (i+1)) = 0 := by
    have hs := sum_range_sub (fun i => r (g.u i)) n
    rw [sum_sub_distrib,hr,g.close] at hs
    simpa [r,reward,along] using hs
  have hp : ∑ i ∈ range n, (p (g.u i)-p (g.u (i+1))) = 0 := by
    rw [sum_range_sub' (fun i => p (g.u i)),g.close]
    simp [p,primitive,along,across]
  have h := sum_le_sum (s:=range n) (fun i hi =>
    arc_lower (g.mono (Nat.le_succ i)) (g.short (mem_range.mp hi)) ha ha' b x y)
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,g.full,← hna] at h
  rw [sum_sub_distrib] at hp
  unfold total
  unfold p at hp;unfold r at hr hs
  linarith only [h,hp,hr,hs]

lemma reproduces (b x y : ℝ) (k : Fin n) :
    g.total b x y (fun t => chord t (g.u k)) = testAt b x y (g.u k) := by
  let E := fun i => endpoint b x y (g.u k) (g.u i)
  have h (i : ℕ) (hi : i ∈ range n) :
      2 * charge b x y (g.u i) (g.u (i+1)) (fun t => chord t (g.u k)) =
        (E i - E (i+1)) - (if i < k.val then 2*(E i - E (i+1)) else 0) := by
    have hi' := mem_range.mp hi
    have hu : g.u k ≤ g.u 0+2*π := by rw [← g.close];exact g.mono k.isLt.le
    have hv : g.u (i+1) ≤ g.u 0+2*π := by rw [← g.close];exact g.mono hi'
    split
    · rename_i hl
      rw [reproduce' _ _ _ _ _ _ (g.mono (Nat.le_succ i)) (g.short hi')
        (by linarith [g.mono (Nat.zero_le i)]) (g.mono hl)]
      unfold E;ring
    · rename_i hl
      rw [reproduce _ _ _ _ _ _ (g.mono (Nat.le_succ i)) (g.short hi')
        (by linarith [g.mono (Nat.zero_le k.val)]) (g.mono (Nat.le_of_not_lt hl))]
      exact (sub_zero _).symm
  have he : E n = -E 0 := by
    unfold E endpoint testAt along
    rw [g.close,show (g.u 0+2*π-g.u k)/2=(g.u 0-g.u k)/2+π by ring,
      cos_add_pi,cos_add_two_pi,sin_add_two_pi,neg_mul]
  have hk : E k = testAt b x y (g.u k) := by simp [E,endpoint]
  have hf : (range n).filter (fun i => i < k.val) = range k.val := by
    ext i; simp; omega
  have hs := sum_congr rfl h
  rw [← mul_sum,sum_sub_distrib,← sum_filter,hf,← mul_sum,sum_range_sub',
    sum_range_sub',he,hk] at hs
  unfold total
  linarith only [hs]
end PolygonStar.Tour
