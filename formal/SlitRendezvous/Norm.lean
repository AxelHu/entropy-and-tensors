import SlitRendezvous.Columns

/-! The L1 column estimates for a continuous and a finite block. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1000000
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]


def mass (m : Measure Ω) (f : Ω → ℝ) := ∫ x, |f x| ∂m

lemma mass_nn (m : Measure Ω) (f : Ω → ℝ) : 0 ≤ mass m f :=
  integral_nonneg (fun _ => abs_nonneg _)

lemma mass_add {m : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f m) (hg : Integrable g m) :
    mass m (fun x => f x + g x) ≤ mass m f + mass m g := by
  unfold mass
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono (hf.add hg).abs (hf.abs.add hg.abs) (fun x => abs_add_le _ _)

def finiteSum (f : ι → Ω → ℝ) (q : ι → ℝ) (x : Ω) := ∑ i, q i*f i x

lemma finiteSum_integ {m : Measure Ω} {f : ι → Ω → ℝ} (q : ι → ℝ)
    (hf : ∀ i, Integrable (f i) m) : Integrable (finiteSum f q) m :=
  integrable_finset_sum _ (f:=fun i x => q i*f i x) fun i _ => (hf i).const_mul _

lemma finiteSum_mass {m : Measure Ω} {f : ι → Ω → ℝ} (q : ι → ℝ)
    (hf : ∀ i, Integrable (f i) m) {u : ℝ} (hu : ∀ i, mass m (f i) ≤ u) :
    mass m (finiteSum f q) ≤ u * weight q := by
  let g := fun i x => |q i*f i x|
  have hi (i) : Integrable (g i) m := ((hf i).const_mul _).abs
  calc
    _ ≤ ∫ x, ∑ i, g i x ∂m := integral_mono (finiteSum_integ q hf).abs
      (integrable_finset_sum _ (f:=g) (fun i _ => hi i)) fun _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∫ x, g i x ∂m := integral_finset_sum _ (f:=g) fun i _ => hi i
    _ ≤ _ := by
      rw [weight, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [g, abs_mul, integral_const_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)

variable {Y : Type*} [MeasurableSpace Y]

def kernelSum (n : Measure Y) (k : Y → Ω → ℝ) (x : Ω) := ∫ y, k y x ∂n

lemma kernel_mass {m : Measure Ω} {n : Measure Y} [IsFiniteMeasure m] [IsFiniteMeasure n]
    {k : Y → Ω → ℝ} (hi : Integrable (Function.uncurry k) (n.prod m))
    {u : ℝ} (hu : ∀ y, mass m (k y) ≤ u) :
    mass m (kernelSum n k) ≤ u * n.real univ := by
  have hi' : Integrable (Function.uncurry (fun y x => |k y x|)) (n.prod m) := hi.abs
  calc
    _ ≤ ∫ x, ∫ y, |k y x| ∂n ∂m :=
      integral_mono hi.integral_prod_right.abs hi'.integral_prod_right
        fun _ => abs_integral_le_integral_abs
    _ = ∫ y, ∫ x, |k y x| ∂m ∂n := (integral_integral_swap hi').symm
    _ ≤ ∫ _ : Y, u ∂n := integral_mono hi'.integral_prod_left (integrable_const _) hu
    _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]
