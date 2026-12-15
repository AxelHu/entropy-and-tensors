import PlanarStar.Estimate

/-! Simple one-site estimates absorb the first harmonics that arise
when the sharp finite-sample kernel is used. -/
open Real Finset
noncomputable section
namespace PlanarStar.Plan
set_option maxHeartbeats 1100000
variable {ι : Type} [Fintype ι] (P : Plan ι)

lemma single_g (i : ι) : P.g i ^ 2 ≤ 4/9*P.D := by
  let f := P.g i
  have h := joint_K P.x P.a (fun _ : Unit => P.x i) (fun _ => (9/4)*f)
  have he : K (P.x i) (P.x i) = C/3 := by rw [K,chord_self,sub_self,cos_zero]; ring
  unfold gram at h
  simp only [Fintype.sum_unique,he] at h
  change 0 ≤ P.D - 2*(9/4*f*f) + 9/4*f*(9/4*f)*(C/3) at h
  change f^2 ≤ _
  linarith only [h,mul_nonneg (sub_nonneg.mpr C_bounds.2.le) (sq_nonneg f)]

lemma single_s (i : ι) : P.s i ^ 2 ≤ P.Z := by
  unfold s Z
  rw [dot_eq,normSq_eq]
  have hh := sin_sq_add_cos_sq (P.x i)
  nlinarith only [congrArg (fun t : ℝ => ((P.z 0)^2+(P.z 1)^2)*t) hh,
    sq_nonneg (sin (P.x i)*P.z 0 - cos (P.x i)*P.z 1)]

lemma single_f (i : ι) : P.f i ^ 2 ≤ 8/9*(P.D+P.Z) := by
  change (P.g i-2/3*P.s i)^2 ≤ _
  linarith only [P.single_g i,P.single_s i,sq_nonneg (P.g i + 2/3*P.s i)]

lemma cross_f (i : ι) : P.f i * P.s i ≤ P.D/6 := by
  change (P.g i-2/3*P.s i)*P.s i ≤ _
  linarith only [P.single_g i,sq_nonneg (3*P.g i - 4*P.s i)]

def modulator : ℝ := 3/(2*C)
lemma modulator_bounds : 0 < modulator ∧ modulator ≤ 6/5 := by
  unfold modulator
  have h := C_pos
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)];linarith [C_bounds.1]

def wide (u v f g : ℝ) :=
  (f*cos u+g*cos v)^2 + (f*sin u+g*sin v)^2

lemma wide_bound (u v f g : ℝ) : wide u v f g ≤ 2*(f^2+g^2) := by
  unfold wide
  linarith only [sq_nonneg (f*cos u-g*cos v),sq_nonneg (f*sin u-g*sin v),
    congrArg (fun t : ℝ => f^2*t) (sin_sq_add_cos_sq u),
    congrArg (fun t : ℝ => g^2*t) (sin_sq_add_cos_sq v)]

def loss (i j : ι) :=
  (-2+(2/5*P.f i+2/5*P.f j))^2 -
   2/3*((modulator*P.z 0+(2/5*P.f i*cos (P.x i)+2/5*P.f j*cos (P.x j)))^2 +
        (modulator*P.z 1+(2/5*P.f i*sin (P.x i)+2/5*P.f j*sin (P.x j)))^2)

lemma loss_eq (i j : ι) :
    5/2*amp (P.f i)^2-5/8*P.loss i j =
      P.f j-P.f i + (5/12*modulator^2*P.Z +
        modulator*(P.f i*P.s i+P.f j*P.s j)/3 +
        wide (P.x i) (P.x j) (P.f i) (P.f j)/15 +
        2/5*P.f i^2-1/10*(P.f i+P.f j)^2) := by
  unfold loss amp s Z wide
  rw [dot_eq,dot_eq,normSq_eq]
  ring

lemma loss_bound (i j : ι) :
    5/2*amp (P.f i)^2-5/8*P.loss i j ≤
      P.f j-P.f i + (3/4*P.D+6/5*P.Z) := by
  rw [P.loss_eq]
  obtain ⟨hp,hb⟩ := modulator_bounds
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hb 2) P.Z0
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (P.cross_f i) (P.cross_f j)) hp.le
  have h₃ := mul_le_mul_of_nonneg_right hb P.D0
  linarith only [P.D0,P.Z0,h₁,h₂,h₃,P.single_f i,P.single_f j,
    wide_bound (P.x i) (P.x j) (P.f i) (P.f j),sq_nonneg (P.f i+P.f j)]
end PlanarStar.Plan
