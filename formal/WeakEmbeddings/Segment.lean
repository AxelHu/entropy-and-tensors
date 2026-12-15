import AffineEmbeddings.Cylinder

/-! Absence of segments gives a uniform open hole along each segment of prescribed length. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Set F}

def NoSegment (Y : Set F) : Prop :=
  ∀ x v : F, v ≠ 0 → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x + t • v ∉ Y

lemma NoSegment.hole_on [FiniteDimensional ℝ F] (ns : NoSegment Y)
    (cp : IsCompact Y) (ne : Y.Nonempty) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Y, ∀ v : F, ‖v‖ = 1 →
      ∃ t ∈ Set.Icc (0:ℝ) a, δ < Metric.infDist (x + t • v) Y := by
  by_contra! hn
  let K : ℕ → Set (F × F) := fun n => {p | p.1 ∈ Y ∧ ‖p.2‖ = 1 ∧
    ∀ t ∈ Set.Icc (0:ℝ) a, Metric.infDist (p.1 + t • p.2) Y ≤ 1/(n+1:ℝ)}
  have closed (n : ℕ) : IsClosed (K n) := by
    unfold K
    simp only [Set.setOf_and, Set.setOf_forall]
    refine (cp.isClosed.preimage continuous_fst).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun t => isClosed_iInter fun _ =>
          isClosed_le ((Metric.continuous_infDist_pt Y).comp ?_) continuous_const))
    fun_prop
  have compact : IsCompact (K 0) := by
    refine (cp.prod (isCompact_sphere (0:F) 1)).of_isClosed_subset (closed _) ?_
    exact fun p hp => ⟨hp.1,Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hp.2.1)⟩
  have dec (n : ℕ) : K (n+1) ⊆ K n := by
    intro p hp
    refine ⟨hp.1,hp.2.1,fun t ht => (hp.2.2 t ht).trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have nonempty (n : ℕ) : (K n).Nonempty := by
    obtain ⟨x,hx,v,hv,H⟩ := hn (1/(n+1:ℝ)) (by positivity)
    exact ⟨(x,v),hx,hv,H⟩
  obtain ⟨⟨x,v⟩,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K dec nonempty compact closed
  have H := Set.mem_iInter.mp h
  have hv : ‖v‖ = 1 := (H 0).2.1
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  obtain ⟨t,ht,ht',hout⟩ := ns x (a • v) (smul_ne_zero ha.ne' hv')
  rw [smul_smul] at hout
  have hp := (Metric.infDist_pos_iff_notMem_closure (x := x + (t*a) • v) ne).mp
    (by rwa [cp.isClosed.closure_eq])
  obtain ⟨n,hlt⟩ := exists_nat_one_div_lt hp
  exact hlt.not_ge ((H n).2.2 _ ⟨mul_nonneg ht ha.le,mul_le_of_le_one_left ha.le ht'⟩)

lemma NoSegment.hole [FiniteDimensional ℝ F] (ns : NoSegment Y)
    (cp : IsCompact Y) (ne : Y.Nonempty) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x v : F, ‖v‖ = 1 →
      ∃ t ∈ Set.Icc (0:ℝ) a, ∀ y ∈ Y, δ ≤ dist (x + t • v) y := by
  obtain ⟨δ,hd,H⟩ := ns.hole_on cp ne ha
  refine ⟨δ/2,half_pos hd,?_⟩
  intro x v hv
  by_cases hn : ∀ y ∈ Y, δ/2 ≤ dist x y
  · exact ⟨0,⟨le_rfl,ha.le⟩,by simpa using hn⟩
  push Not at hn
  obtain ⟨z,hz,hxz⟩ := hn
  obtain ⟨t,ht,hh⟩ := H z hz v hv
  refine ⟨t,ht,?_⟩
  intro y hy
  have h := (hh.trans_le (Metric.infDist_le_dist_of_mem hy)).trans_le
    (dist_triangle _ (x+t • v) _)
  rw [dist_add_right,dist_comm z x] at h
  linarith only [h,hxz]

end WeakEmbeddings
