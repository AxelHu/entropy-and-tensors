import StarRatio.Mean

/-! Positive tensor expansion gives the angular part of the selector inequality. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι]

def angular (f : ℝ → ℝ) (x : ι → Shell E) (r : ι → ℝ) (i j : ι) :=
  weight (r i) (r j) * (f (q (r i) (r j)*⟪(x i:E),(x j:E)⟫)-mean E f (q (r i) (r j)))

lemma angular_monomial (x : ι → Shell E) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (n : ℕ) : Positive (angular (fun t => t^(n+1)) x r) := by
  have he (i j) : angular (fun t => t^(n+1)) x r i j =
      amp (q (r i) (r j)) * (q (r i) (r j))^n *
      (⟪(x i:E),(x j:E)⟫^(n+1)-mom E (n+1)) := by
    rw [angular,mean_mon,mul_pow,← weight_amp (hr i) (hr j),pow_succ (q _ _)]
    ring
  intro a
  simp_rw [he]
  exact ((Schur.amp_kernel hr).mul ((Schur.q_kernel hr).pow n)) _ (centered x (n+1)) a

lemma angular_cone (x : ι → Shell E) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {f : ℝ → ℝ} (hf : Cone f) : Positive (angular f x r) := by
  induction hf with
  | zero => intro a;simp [angular,mean_zero]
  | mon n => exact angular_monomial x hr n
  | @add f g hf hg ih jh =>
    have h (i j : ι) : angular (fun t => f t+g t) x r i j =
        angular f x r i j + angular g x r i j := by
      simp only [angular,mean_add E hf hg]
      ring
    intro a
    simpa only [h,mul_add,sum_add_distrib] using add_nonneg (ih a) (jh a)
  | @scale f c hc hf ih =>
    intro a
    have h (i j : ι) : a i*a j*angular (fun t => c*f t) x r i j =
        c*(a i*a j*angular f x r i j) := by
      simp only [angular,mean_scale]
      ring
    simp only [h,←mul_sum]
    exact mul_nonneg hc (ih a)

lemma angular_positive (x : ι → Shell E) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    Positive (angular saving x r) := by
  have ht (i j) : Tendsto (fun n => angular (trunc n) x r i j)
      atTop (𝓝 (angular saving x r i j)) := by
    obtain ⟨hp,hb⟩ := q_range (hr i) (hr j)
    exact ((trunc_limit (abs_arg hp.le hb (inner_shell (x i) (x j)))).sub
      (mean_limit E hp.le hb)).const_mul _
  intro a
  have h := tendsto_finset_sum (univ : Finset ι) fun i _ =>
    tendsto_finset_sum (univ : Finset ι) fun j _ => (ht i j).const_mul (a i*a j)
  exact ge_of_tendsto h (Eventually.of_forall fun n => angular_cone x hr (trunc_cone n) a)

end StarRatio
