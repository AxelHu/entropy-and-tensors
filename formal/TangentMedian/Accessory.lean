import TangentMedian.Height

/-! Price bound for a path with auxiliary legs. Here L is the sum of
the log bond budget and the log matrix dimension. B is the total log
local-rank budget on the original sites. -/
noncomputable section
namespace TangentMedian
open Finset
open Set (Icc)

theorem accessory {ι : Type*} [Fintype ι] {D L H : ℝ} (hL : 0 < L) (hD : D ≤ 1)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (f : ι → ℝ → ℝ) (R : ∀ i, Rail D (f i))
    (price : ∀ s : ι → ℝ, (∀ i, s i ∈ Icc 0 D) →
      H ≤ L*D + ∑ i, a i * f i (s i)) :
    H-L ≤ (∑ i, a i)^2 / (2*L) := by
  choose s F using fun i => (R i).foot
  let h := Real.sqrt (2*(1-D))
  have he : h^2=2*(1-D) := Real.sq_sqrt (by linarith)
  have Hh : (∑ i, a i * f i (s i)) ≤ (∑ i, a i)*h := by
    rw [sum_mul]
    refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i))
    nlinarith only [(F i).height_sq (R i),he,show 0 ≤ h from Real.sqrt_nonneg _]
  have hp := (price s (fun i => (F i).1)).trans (add_le_add le_rfl Hh)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*L)]
  nlinarith only [mul_le_mul_of_nonneg_right hp hL.le,
    congrArg (fun x => L^2*x) he,sq_nonneg (L*h-(∑ i,a i))]

end TangentMedian
