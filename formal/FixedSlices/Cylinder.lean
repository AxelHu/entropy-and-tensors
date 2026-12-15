import FixedSlices.OuterMass

/-! Independent uniform letters and mass bounds at every scale. -/
noncomputable section
namespace FixedSlices
open Filter Topology Finset Metric MeasureTheory
open scoped Classical
open DiagonalDimension SimilarityDimension
universe u

variable (B : ℕ → Type u) [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)]
  {Z : Type*} [MetricSpace Z] {d : ℝ}


def stream : Measure (∀ i, B i) :=
  Measure.infinitePi (fun i => digitLaw (uniform (B i)))

instance stream_prob : IsProbabilityMeasure (stream B) := by unfold stream; infer_instance

def Cyl (x : ∀ i, B i) (n : ℕ) := {y : ∀ i, B i | ∀ i < n, y i = x i}

lemma cyl_mass (x : ∀ i, B i) (n : ℕ) :
    (stream B).real (Cyl B x n) = ∏ i ∈ range n, (Fintype.card (B i) : ℝ)⁻¹ := by
  have e : Cyl B x n = Set.pi (↑(range n) : Set ℕ) (fun i => ({x i} : Set (B i))) := by
    ext y
    simp [Cyl,Set.mem_pi]
  rw [e,measureReal_def,stream,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [digitLaw_single,ENNReal.toReal_ofReal (uniform_pos _).le]
  rfl

lemma cyl_small (p : Pace) (hc : ∀ i, Real.exp ((d-p.loss i)*p.step i) ≤ Fintype.card (B i))
    (x : ∀ i, B i) (n : ℕ) :
    (stream B).real (Cyl B x n) ≤ Real.exp (-(d*p.T n - p.err n)) := by
  rw [cyl_mass,Pace.T,Pace.err,mul_sum,←sum_sub_distrib,←sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
  rw [Real.exp_neg,←sub_mul]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) (hc i)

lemma stream_thin (p : Pace) (hc : ∀ i, Real.exp ((d-p.loss i)*p.step i) ≤ Fintype.card (B i))
    (f : (∀ i, B i) → Z) (h : ∀ x y n, dist (f x) (f y) ≤ p.r n → ∀ i < n, x i = y i)
    (b : ℝ) (hb : 0 < b) (hd : b < d) : Thin (stream B) f b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (p.overhead hb hd 0)
  filter_upwards [Ioo_mem_nhdsGT (p.r_pos N)] with r hr T ht
  rcases T.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · rw [measureReal_empty]
    exact Real.rpow_nonneg hr.1.le _
  have he : ∃ n, p.r (n+1) < r := by
    obtain ⟨n,hn⟩ := (p.decay.eventually_lt_const hr.1).exists
    exact ⟨n,(p.r_anti (Nat.lt_succ_self n)).trans hn⟩
  let n := Nat.find he
  have hn : p.r (n+1) < r := Nat.find_spec he
  have hle : N ≤ n := by
    by_contra! hh
    exact hr.2.not_ge ((p.r_anti.antitone hh).trans hn.le)
  have hl : r ≤ p.r n := by
    cases hn' : n with
    | zero => exact hr.2.le.trans (p.r_anti.antitone (Nat.zero_le _))
    | succ m =>
      have hm : m < Nat.find he := by change m < n;omega
      exact le_of_not_gt (Nat.find_min he hm)
  refine (measureReal_mono (show T ⊆ Cyl B x n from
    fun y hy => h _ _ _ ((ht y hy x hx).trans hl))).trans ((cyl_small B p hc x n).trans ?_)
  refine le_trans ?_ (Real.rpow_le_rpow (p.r_pos _).le hn.le hb.le)
  rw [Real.rpow_def_of_pos (p.r_pos _),Pace.r,Real.log_exp,Real.exp_le_exp]
  linarith only [hN n hle]

end FixedSlices
