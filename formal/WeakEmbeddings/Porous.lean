import WeakEmbeddings.Cluster
import WeakEmbeddings.SegmentFamily

/-! Boundedly many nearby distinct cylinder maps prevent a weak tangent containing a segment. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F}

lemma Clusters.holes [Fintype A] [FiniteDimensional ℝ F] (hc : Clusters ψ Y)
    (hy : Attr ψ Y) (ns : NoSegment Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ), 0 < r → r < 1 →
      ∀ x v : F, ‖v‖ = 1 → ∃ t ∈ Set.Icc (0:ℝ) r,
        ∀ y ∈ Y, δ*r ≤ dist (x+t • v) y := by
  obtain ⟨b,u,hb,hu,hbu⟩ := hy.ratios
  obtain ⟨M,hM⟩ := hc 2 (by norm_num)
  obtain ⟨δ,hd,hd',H⟩ := ns.many hy.cp hy.ne hb M
  refine ⟨δ,hd,?_⟩
  intro r hr hr' x v hv
  obtain ⟨T,ht,ht'⟩ := hM r hr x
  let P := T.filter (fun p => b*r ≤ p.r ∧ p.r ≤ r)
  obtain ⟨t,htt,hh⟩ := H P ((card_filter_le _ _).trans ht) r hr
    (fun _ h => (mem_filter.mp h).2) x v hv
  refine ⟨t,htt,?_⟩
  intro y hyy
  by_contra! hn
  have hxy : dist y x ≤ 2 * r := by
    have h := dist_triangle y (x+t • v) x
    rw [dist_comm y (x+t • v),dist_eq_norm (x+t • v) x,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg htt.1,hv,mul_one] at h
    linarith only [h,hn,htt.2,mul_le_of_le_one_left hr.le hd']
  obtain ⟨w,hw,z,hz,he⟩ := hy.stop (fun j => (hbu j).2) hu hr hyy
  have hw' : word ψ w ∈ P := mem_filter.mpr
    ⟨ht' w hw y ⟨z,hz,he⟩ hxy,(hw.lower (fun i => (hbu i).1) hr').le,hw.upper⟩
  have h := hh _ hw' _ hz
  rw [he] at h
  exact hn.not_ge h

lemma step_round (x v : F) (hv : 0 < ‖v‖) {m : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ m*‖v‖) :
    ∃ j ≤ m, dist (x + t • (‖v‖⁻¹ • v)) (x + j • v) < ‖v‖ := by
  refine ⟨⌊t / ‖v‖⌋₊,Nat.floor_le_of_le ((div_le_iff₀ hv).mpr hu),?_⟩
  rw [dist_add_left,dist_eq_norm,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    ← div_eq_mul_inv,← sub_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (div_nonneg ht hv.le)))]
  exact mul_lt_of_lt_one_left hv (by linarith only [Nat.lt_floor_add_one (t / ‖v‖)])

lemma near_line (x v : F) (m : ℕ) :
    dist x (x+m • v) = m * ‖v‖ := by
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,← Nat.cast_smul_eq_nsmul ℝ,
    norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]

lemma Clusters.avoids [Fintype A] [FiniteDimensional ℝ F] (hc : Clusters ψ Y)
    (hy : Attr ψ Y) (ns : NoSegment Y) :
    ∃ m : ℕ, AdditiveGrowth.avoids Y m (1/4) := by
  obtain ⟨δ,hd,H⟩ := hc.holes hy ns
  obtain ⟨D,hD,hdist⟩ := hy.bds
  obtain ⟨m,hm⟩ := exists_nat_gt ((4*D)/δ+2)
  have hm' : 2 < (m:ℝ) := by
    have : 0 < D := one_pos.trans_le hD
    exact (lt_add_of_pos_left _ (by positivity)).trans hm
  have hmd : 4*D < ((m:ℝ)-2)*δ := (div_lt_iff₀ hd).mp (by linarith)
  refine ⟨m,?_⟩
  intro x hx v hv
  by_contra! hn
  have hp := norm_pos_iff.mpr hv
  let r := min (1/2:ℝ) (m * ‖v‖)
  have hr : 0 < r := lt_min (by norm_num) (mul_pos (by linarith) hp)
  have hr' : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨t,⟨ht,ht'⟩,hh⟩ := H r hr hr' x (‖v‖⁻¹ • v) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne'])
  obtain ⟨j,hj,h⟩ := step_round x v hp ht (ht'.trans (min_le_right _ _))
  obtain ⟨y,hy',he⟩ := hn j hj
  have hsmall : δ*r < 2 * ‖v‖ := by
    linarith only [hh y hy',dist_triangle (x+t • (‖v‖⁻¹ • v)) (x+j • v) y,h,he,hp]
  rcases min_choice (1/2:ℝ) (m * ‖v‖) with h|h
  · change r = _ at h
    obtain ⟨z,hz,hz'⟩ := hn m le_rfl
    have hu := dist_triangle x z (x+m • v)
    rw [near_line,dist_comm z] at hu
    rw [h] at hsmall
    linarith only [hu,hz',hdist x hx z hz,hmd,
      mul_lt_mul_of_pos_left hsmall (show 0 < (m:ℝ)-2 by linarith),hp]
  change r = _ at h
  rw [h,← mul_assoc] at hsmall
  have := lt_of_mul_lt_mul_right hsmall hp.le
  linarith

lemma avoids_back {m : ℕ} (h : AdditiveGrowth.avoids Y m (1/4)) (p : Sim F) :
    AdditiveGrowth.avoids (p.act ⁻¹' Y) m (1/4) := by
  intro x hx v hv
  have hu : p.U v ≠ 0 := by simpa using hv
  obtain ⟨j,hj,hj'⟩ := h (p.act x) hx (p.r • p.U v) (smul_ne_zero p.ne hu)
  refine ⟨j,hj,?_⟩
  intro z hz
  apply lt_of_mul_lt_mul_left _ p.pos.le
  have he : p.act (x + j • v) = p.act x + j • (p.r • p.U v) := by
    rw [Sim.act,map_add,map_nsmul,smul_add,smul_comm p.r j,← add_assoc]
    rfl
  rw [← Sim.dist_act,he,mul_left_comm,← LinearIsometryEquiv.norm_map p.U v,
    ← Real.norm_of_nonneg p.pos.le,← norm_smul,Real.norm_of_nonneg p.pos.le]
  exact hj' (p.act z) hz

end WeakEmbeddings
