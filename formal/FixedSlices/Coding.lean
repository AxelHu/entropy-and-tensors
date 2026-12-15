import FixedSlices.Tower

/-! A compact coding space with a quantitative decoding radius. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


namespace Tower
open Metric MeasureTheory
variable {D : SIFS A E} {V : Submodule ℝ E} {d : ℝ} (s : Tower D V d)

variable [FiniteDimensional ℝ E]


lemma has_limit (x : s.Path) : ∃ z : E, Tendsto (fun n => s.run x n 0) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := ((s.time.decay.mul_const (D.radius:ℝ)).eventually_lt_const
    (by simpa using hε : (0:ℝ)*D.radius < ε)).exists
  exact ⟨N,fun n hn => (s.dist_trunc x hn).trans_lt hN⟩

def code (x : s.Path) : E := (s.has_limit x).choose

lemma converges (x : s.Path) (z : E) : Tendsto (fun n => s.run x n z) atTop (𝓝 (s.code x)) := by
  refine (s.has_limit x).choose_spec.congr_dist ?_
  simpa only [s.dist_run,zero_mul] using s.time.decay.mul_const (dist (0:E) z)

lemma tail (x : s.Path) (n : ℕ) :
    ∃ u : E, ‖u‖ ≤ (D.radius:ℝ) ∧ s.code x = s.run x n u := by
  have hcont : Continuous (s.run x n) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp_rw [s.dist_run]
    simpa only [mul_zero] using
      (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (α:=E) (x:=𝓝 z))).const_mul (s.time.r n)
  have hm : s.code x ∈ s.run x n '' closedBall 0 (D.radius:ℝ) := by
    refine ((isCompact_closedBall _ _).image hcont).isClosed.mem_of_tendsto (s.converges x 0) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨u,hu,he⟩ := s.remaining x hm 0 (by simp)
    exact ⟨u,by simpa [mem_closedBall] using hu,he.symm⟩
  obtain ⟨u,hu,he⟩ := hm
  exact ⟨u,by simpa [mem_closedBall] using hu,he.symm⟩

lemma close (x : s.Path) (n : ℕ) :
    dist (s.code x) (s.run x n 0) ≤ s.time.r n * (D.radius:ℝ) := by
  obtain ⟨u,hu,he⟩ := s.tail x n
  rw [he,s.dist_run,dist_zero_right]
  exact mul_le_mul_of_nonneg_left hu (s.time.r_pos _).le

lemma recover (x y : s.Path) (n : ℕ) (h : dist (s.code x) (s.code y) ≤ s.time.r n) :
    ∀ i < n, x i = y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (h.trans (s.time.r_anti (Nat.lt_succ_self n)).le)
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hn|rfl
    · exact he _ hn
    by_contra hne
    obtain ⟨u,hu,hx⟩ := s.tail x (i+1)
    obtain ⟨v,hv,hy⟩ := s.tail y (i+1)
    rw [hx,hy,run,run,s.agree he,s.dist_run,s.scale,dist_eq_norm] at h
    have hc := (s.p i).spread hne hu hv
    have hz := le_of_mul_le_mul_left h (s.time.r_pos i)
    exact hc.not_ge (hz.trans (le_mul_of_one_le_right (s.p i).pos.le
      (le_add_of_nonneg_left (Nat.cast_nonneg _))))

def core := Set.range s.code

lemma inside {X : Set E} (hk : IsClosed X) (hn : X.Nonempty)
    (ha : ∀ a, Set.MapsTo (D.letter a) X X) : s.core ⊆ X := by
  obtain ⟨z,hz⟩ := hn
  rintro _ ⟨x,rfl⟩
  exact hk.mem_of_tendsto (s.converges x z)
    (Eventually.of_forall fun n => s.run_in ha x n hz)

lemma compact : IsCompact s.core := by
  letI : ∀ i, TopologicalSpace (s.alph i) := fun _ => ⊥
  letI : ∀ i, DiscreteTopology (s.alph i) := fun _ => ⟨rfl⟩
  apply isCompact_range
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := ((s.time.decay.mul_const (D.radius:ℝ)).eventually_lt_const
    (by rw [zero_mul];exact half_pos hε : (0:ℝ)*D.radius < ε/2)).exists
  have he : ∀ᶠ y : s.Path in 𝓝 x, ∀ i : Fin n, y i.val = x i.val := by
    refine eventually_all.mpr fun i => ?_
    apply tendsto_pure.mp
    rw [←nhds_discrete]
    exact (continuous_apply _).tendsto x
  filter_upwards [he] with y hy
  have ht := s.close y n
  rw [s.agree (x:=y) (y:=x) (n:=n) (fun i hi => hy ⟨i,hi⟩)] at ht
  exact (dist_triangle_right _ _ (s.run x n 0)).trans_lt
    (by linarith only [ht,hn,s.close x n])

end Tower
end FixedSlices
