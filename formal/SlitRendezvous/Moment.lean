import SlitRendezvous.Blocks

/-! All six weighted endpoint equations are added before bounding the regular density. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1000000
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]


def envelope (w : ι → Ω → ℝ) (x : Ω) := ∑ i, |w i x|

lemma envelope_meas {w : ι → Ω → ℝ} (hw : ∀ i, Measurable (w i)) :
    Measurable (envelope w) := by
  exact Finset.measurable_sum _ fun i _ => (continuous_abs.measurable.comp (hw i))

omit [MeasurableSpace Ω] in
lemma component_abs {w : ι → Ω → ℝ} (i : ι) (x : Ω) :
    |w i x| ≤ envelope w x :=
  Finset.single_le_sum (f:=fun j => |w j x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma moment_cost {m : Measure Ω} {f : Ω → ℝ} {w : ι → Ω → ℝ}
    (hf : Integrable f m) (hw : ∀ i, Measurable (w i)) {C : ℝ}
    (hb : ∀ x, |envelope w x| ≤ C) :
    weight (fun i => ∫ x, w i x * f x ∂m) ≤ mass m (weighted (envelope w) f) := by
  let g := fun i x => |w i x*f x|
  have hg (i) : Integrable (g i) m := (weighted_solution hf (hw i)
    (u:=C) (fun x => (component_abs i x).trans ((le_abs_self _).trans (hb x)))).abs
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => (abs_integral_le_integral_abs (f:=fun x => w i x*f x) (μ:=m)))).trans ?_
  change (∑ i, ∫ x, g i x ∂m) ≤ _
  rw [← integral_finset_sum _ (f:=g) (fun i _ => hg i)]
  apply le_of_eq
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hs : 0 ≤ envelope w x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [g,weighted,abs_mul,abs_of_nonneg hs]
  exact (Finset.sum_mul _ _ _).symm

omit [MeasurableSpace Ω] in
lemma grouped_weight (g : Ω → ℝ) (A : ι → Ω → ℝ) (q : ι → ℝ) :
    weighted g (finiteSum A q) = finiteSum (fun i => weighted g (A i)) q := by
  funext x
  simp only [weighted, finiteSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma weighted_finite {m : Measure Ω} {f : Ω → ℝ} {g : Ω → ℝ}
    (hf : Integrable f m) (hg : Measurable g) {u : ℝ} (hb : ∀ x, |g x| ≤ u)
    {A : ι → Ω → ℝ} (q : ι → ℝ) (hA : ∀ i, Integrable (A i) m)
    {v : ℝ} (hs : ∀ i, mass m (weighted g (A i)) ≤ v) :
    mass m (weighted g (fun x => f x + finiteSum A q x)) ≤ u * mass m f + v * weight q := by
  have eq : weighted g (fun x => f x + finiteSum A q x) =
      fun x => weighted g f x + finiteSum (fun i => weighted g (A i)) q x := by
    rw [← grouped_weight]
    funext x
    simp only [weighted,mul_add]
  rw [eq]
  have hj i := weighted_solution (hA i) hg hb
  exact (mass_add (weighted_solution hf hg hb) (finiteSum_integ q hj)).trans
    (add_le_add (weighted_mass hf hg hb) (finiteSum_mass q hj hs))
