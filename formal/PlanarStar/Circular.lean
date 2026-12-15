import StarRatio.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Circle kernels. We write angles as real numbers; none of the
statements below depend on the chosen representatives. -/

noncomputable section
namespace PlanarStar
open Real Finset Filter Topology
open StarRatio (Positive Schur saving)
set_option maxHeartbeats 750000
variable {ι : Type*} [Fintype ι]

def C := 4 / π
def L : ℝ := 14/11
def H : ℝ := 51/40
def chord (x y : ℝ) := 2 * |sin ((x-y)/2)|
def projK (x y : ℝ) := (2-C)+(2*C/3)*cos (x-y)
def residual (t x y : ℝ) := 2-chord x y-t*projK x y
def K (x y : ℝ) := C-chord x y-(2*C/3)*cos (x-y)
def G (x y : ℝ) := H-chord x y-(28/33)*cos (x-y)

lemma L_lt_C : L < C := by
  unfold L C
  rw [lt_div_iff₀ pi_pos]
  linarith [pi_lt_d4]
lemma C_lt_H : C < H := by
  unfold H C
  rw [div_lt_iff₀ pi_pos]
  linarith [pi_gt_d4]
lemma C_pos : 0 < C := by unfold C; positivity
lemma C_bounds : 5/4 < C ∧ C < 4/3 := by
  constructor
  · exact lt_trans (by norm_num [L]) L_lt_C
  · exact lt_trans C_lt_H (by norm_num [H])
lemma chord_comm (x y) : chord x y = chord y x := by
  rw [chord,chord,← neg_sub y x,neg_div,sin_neg,abs_neg]
lemma chord_bounds (x y) : 0 ≤ chord x y ∧ chord x y ≤ 2 := by
  unfold chord
  exact ⟨by positivity,by linarith [abs_sin_le_one ((x-y)/2)]⟩
@[simp] lemma chord_self (x) : chord x x = 0 := by simp [chord]
lemma chord_sq (x y) : chord x y ^ 2 = 2-2*cos (x-y) := by
  unfold chord
  rw [mul_pow,sq_abs,sin_sq_eq_half_sub,two_mul,add_halves]
  ring
lemma residual_comm (t x y) : residual t x y = residual t y x := by
  unfold residual projK
  rw [chord_comm,cos_sub,cos_sub]; ring
lemma K_comm (x y) : K x y = K y x := by
  unfold K
  rw [chord_comm,cos_sub,cos_sub]; ring
lemma G_comm (x y) : G x y = G y x := by
  unfold G
  rw [chord_comm,cos_sub,cos_sub]; ring

lemma schur_cos (x : ι → ℝ) : Schur (fun i j => cos (x i-x j)) := by
  simp only [cos_sub]
  exact (Schur.gram _).add (Schur.gram _)

def base (x y : ℝ) := 1 - chord x y/2
lemma schur_base (x : ι → ℝ) : Schur (fun i j => base (x i) (x j)) := by
  let g := fun i j => (1/2:ℝ)*(1+cos (x i-x j))
  have hp : Schur g := (Schur.one.add (schur_cos x)).scale (by norm_num)
  have hb (i j) : |g i j| ≤ 1 := by
    unfold g
    rw [abs_le]; constructor <;> linarith [cos_le_one (x i-x j), neg_one_le_cos (x i-x j)]
  have he (i j) : saving (g i j) = base (x i) (x j) := by
    unfold saving base
    have e : 1-g i j = (chord (x i) (x j)/2)^2 := by
      rw [div_pow,chord_sq]
      unfold g; ring
    rw [e,sqrt_sq (by linarith [(chord_bounds (x i) (x j)).1])]
  simpa only [he] using hp.saving hb

lemma residual_start (x : ι → ℝ) : Positive (fun i j => residual 0 (x i) (x j)) := by
  have he (a b) : residual 0 a b = 2 * base a b := by unfold residual base; ring
  simp only [he]
  exact ((schur_base x).scale (show (0:ℝ) ≤ 2 by norm_num)).positive

end PlanarStar
