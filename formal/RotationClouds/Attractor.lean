import RotationClouds.Maps

/-! Compact fixed set and its two marked points. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {E : Type*} [MetricSpace E]

structure Fixed (f : Letter → E → E) (K : Set E) : Prop where
  nonempty : K.Nonempty
  compact : IsCompact K
  inv : K = ⋃ i, f i '' K

lemma Fixed.step {f : Letter → E → E} {K : Set E} (h : Fixed f K)
    (i : Letter) {x : E} (hx : x ∈ K) : f i x ∈ K :=
  h.inv.symm ▸ (Set.mem_iUnion.mpr ⟨i,Set.mem_image_of_mem _ hx⟩ : f i x ∈ ⋃ i,f i '' K)

lemma Fixed.peel {f : Letter → E → E} {K : Set E} (h : Fixed f K)
    {x : E} (hx : x ∈ K) : ∃ i y, y ∈ K ∧ f i y = x := by
  rw [h.inv] at hx
  exact Set.mem_iUnion.mp hx

lemma fixed_of_orbit {f : Letter → E → E} {R : Set E} (hR : IsCompact R)
    (c : ∀ i, Continuous (f i)) (h : ∀ i, Set.MapsTo (f i) R R)
    {z : E} (hz : z ∈ R) {d : Letter} (hd : f d z = z) :
    ∃ K, Fixed f K ∧ K ⊆ R ∧ z ∈ K := by
  let S : Set E := Set.range (fun w : List Letter => w.foldr f z)
  have hs : S ⊆ R := by
    rintro _ ⟨w,rfl⟩
    induction w with
    | nil => exact hz
    | cons i w ih => exact h i ih
  have sz : z ∈ S := ⟨[],rfl⟩
  have hs' := closure_minimal hs hR.isClosed
  have hc := hR.of_isClosed_subset isClosed_closure hs'
  have h0 := subset_closure sz
  refine ⟨closure S,⟨⟨z,h0⟩,hc,?_⟩,hs',h0⟩
  refine Set.Subset.antisymm (closure_minimal ?_ (isCompact_iUnion
    (fun i => hc.image (c i))).isClosed) (Set.iUnion_subset ?_)
  · rintro _ ⟨w,rfl⟩
    cases w with
    | nil => exact Set.mem_iUnion.mpr ⟨d,z,h0,hd⟩
    | cons i w => exact Set.mem_iUnion.mpr ⟨i,_,subset_closure (show w.foldr f z ∈ S from
        ⟨w,rfl⟩),rfl⟩
  · intro i
    refine (image_closure_subset_closure_image (s:=S) (c i)).trans (closure_mono ?_)
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨i::w,rfl⟩


variable {f : Letter → E → E} {K L : Set E}

lemma Fixed.inside (h : Fixed f K) (h' : Fixed f L)
    (hc : ∀ d x y, dist (f d x) (f d y) ≤ dist x y / 2) : K ⊆ L := by
  obtain ⟨y,hy⟩ := h'.nonempty
  obtain ⟨R,hR⟩ := h.compact.isBounded.subset_closedBall y
  have ht : ∀ n : ℕ, ∀ x ∈ K, ∃ z ∈ L, dist x z ≤ R * (1/2:ℝ)^n := by
    intro n
    induction n with
    | zero =>
      exact fun x hx => ⟨y,hy,by rw [pow_zero,mul_one];exact mem_closedBall.mp (hR hx)⟩
    | succ n ih =>
      intro x hx
      obtain ⟨i,u,hu,rfl⟩ := h.peel hx
      obtain ⟨v,hv,hd⟩ := ih u hu
      refine ⟨f i v,h'.step i hv,(hc i u v).trans ?_⟩
      rw [pow_succ]
      linarith
  intro x hx
  rw [← h'.compact.isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  have he : Tendsto (fun n => R * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  obtain ⟨z,hz,hz'⟩ := ht n x hx
  exact ⟨z,hz,hz'.trans_lt hn⟩

lemma Fixed.unique (h : Fixed f K) (h' : Fixed f L)
    (hc : ∀ d x y, dist (f d x) (f d y) ≤ dist x y / 2) : K = L :=
  Set.Subset.antisymm (h.inside h' hc) (h'.inside h hc)


variable {t : ℝ}

lemma sim_continuous (h : 0 < t) (h' : t < 1 / 2) (i : Letter) : Continuous (F t i) := by
  rw [continuous_iff_continuousAt]
  exact fun x => Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨ε,hε,fun {y} hy => (sim h i y x).trans_le (mul_le_of_le_one_left dist_nonneg
      (by linarith)) |>.trans_lt hy⟩

lemma sim_closed (h : 0 < t) (h' : t < 1 / 2) (i : Letter) :
    Set.MapsTo (F t i) (closedBall 0 1) (closedBall 0 1) := by
  intro x hx
  have h₁ : dist (F t i x) (F t i 0) ≤ t := by
    rw [sim h]
    exact mul_le_of_le_one_right h.le (mem_closedBall.mp hx)
  have h₂ : dist (F t i 0) 0 ≤ 1 - t := by
    cases i with
    | some j => rw [zero_fixed,dist_self]; linarith
    | none =>
      rw [F,smul_zero,zero_add,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1-t),← dist_zero_right,north_dist,mul_one]
  apply mem_closedBall.mpr
  linarith [dist_triangle (F t i x) (F t i 0) 0]

lemma sim_unique (h : 0 < t) (h' : t < 1 / 2) {K L : Set Space}
    (hk : Fixed (F t) K) (hl : Fixed (F t) L) : K = L := by
  apply hk.unique hl
  intro i x y
  rw [sim h]
  nlinarith [dist_nonneg (x:=x) (y:=y)]

lemma attractor (h : 0 < t) (h' : t < 1 / 2) :
    ∃ K : Set Space, Fixed (F t) K ∧ K ⊆ closedBall 0 1 ∧ 0 ∈ K ∧ north ∈ K := by
  have hb : IsCompact (closedBall (0:Space) 1) := isCompact_closedBall _ _
  obtain ⟨K,hk,hb',hz⟩ := fixed_of_orbit hb (sim_continuous h h') (sim_closed h h')
    (mem_closedBall_self (by norm_num)) (zero_fixed t false)
  obtain ⟨L,hl,_,hv⟩ := fixed_of_orbit hb (sim_continuous h h') (sim_closed h h')
    (mem_closedBall.mpr north_dist.le) (north_fixed t)
  exact ⟨K,hk,hb',hz,sim_unique h h' hl hk ▸ hv⟩

end RotationClouds
