import FixedSlices.Labels
import FixedSlices.Tubes

/-! Hausdorff dimension of the footprint of the regular compact subset. -/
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


def patch {n : ℕ} (u : s.QuotWord n) : Set E :=
  {z | ∃ x : s.Path, s.lab x n = u ∧ z = shadow V (s.code x)}

lemma patch_cover (n : ℕ) : shadow V '' s.core ⊆ ⋃ u : s.QuotWord n, s.patch u := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact Set.mem_iUnion.mpr ⟨_,x,rfl,rfl⟩

lemma near_patch (x : s.Path) (n : ℕ) :
    dist (shadow V (s.code x)) (shadow V (s.run x n 0)) ≤ s.time.r n * D.radius := by
  rw [dist_eq_norm,←map_sub]
  exact (shadow_bound V _).trans (by simpa only [dist_eq_norm] using s.close x n)

lemma patch_width (hv : D.Stable V) {n : ℕ} (u : s.QuotWord n) :
    ediam (s.patch u) ≤ ENNReal.ofReal (s.time.r n * (2*D.radius)) := by
  refine ediam_le_of_forall_dist_le ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have he : shadow V (s.run y n 0) = shadow V (s.run x n 0) := by
    apply (shadow_eq V).mpr
    apply s.run_mod hv x y _ (by simp)
    exact fun i hi => ((s.p i).pile_label V _ _).mp
      (congrArg Subtype.val (congrFun (hy.trans hx.symm) ⟨i,hi⟩))
  have h := s.near_patch y n
  rw [he] at h
  exact (dist_triangle_right _ _ (shadow V (s.run x n 0))).trans
    (by linarith only [h,s.near_patch x n])

lemma at_most (hv : D.Stable V) {X : Set E} (hk : IsCompact X) (hn : X.Nonempty)
    (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d) :
    dimH (shadow V '' s.core) ≤ ENNReal.ofReal (d-finrank ℝ V) := by
  by_contra! h
  obtain ⟨a,ha',h1,h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hh : d-finrank ℝ V < a := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (bot_le.trans_lt h1))).mp h1
  apply h2.not_ge
  let K := 2*(D.radius:ℝ)
  have hK : 0 ≤ K := by unfold K; positivity
  have hr : Tendsto (fun n => ENNReal.ofReal (s.time.r n * K)) atTop
      (𝓝 0) := by simpa using ENNReal.tendsto_ofReal (s.time.decay.mul_const K)
  rw [ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ a)]
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b:=ENNReal.ofReal (K^a)) ?_
  refine (Measure.hausdorffMeasure_le_liminf_sum (ι:=s.QuotWord) a _ _ hr
    (fun _ u => s.patch u) (Eventually.of_forall fun _ u => s.patch_width hv u)
    (Eventually.of_forall s.patch_cover)).trans ?_
  refine liminf_le_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [s.time.error_small (sub_pos.mpr hh)] with n hn'
  have hs : (Fintype.card (s.QuotWord n):ℝ) * s.time.r n ^ a ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (s.count hk hn ha hd he n)
      (Real.rpow_nonneg (s.time.r_pos n).le a)).trans ?_
    rw [Real.rpow_def_of_pos (s.time.r_pos n),Pace.r,Real.log_exp,←Real.exp_add,
      Real.exp_le_one_iff]
    linarith only [hn']
  calc
    _ ≤ ∑ _ : s.QuotWord n, ENNReal.ofReal ((s.time.r n)^a * K^a) := by
      refine sum_le_sum fun u _ => ?_
      have hu := ENNReal.rpow_le_rpow (s.patch_width hv u) (by linarith : 0 ≤ a)
      rwa [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (s.time.r_pos _).le hK) (by linarith : 0 ≤ a),
        Real.mul_rpow (s.time.r_pos _).le hK] at hu
    _ ≤ _ := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        mul_nonneg (Real.rpow_nonneg (s.time.r_pos _).le _) (Real.rpow_nonneg hK _)),
        sum_const,card_univ,nsmul_eq_mul,←mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.rpow_nonneg hK _) hs)

lemma at_least :
    ENNReal.ofReal (d-finrank ℝ V) ≤ dimH (shadow V '' s.core) := by
  letI : ∀ i, MeasurableSpace (s.alph i) := fun _ => ⊤
  letI : ∀ i, MeasurableSingletonClass (s.alph i) := fun _ => ⟨fun _ => trivial⟩
  refine lower_shadow V (stream s.alph) s.code (R:=D.radius) (by positivity) ?_
    (stream_thin s.alph s.time s.size s.code s.recover)
  intro x
  obtain ⟨u,hu,he⟩ := s.tail x 0
  rw [he]; exact hu

end Tower
end FixedSlices
