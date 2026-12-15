import ExtremeBalls.Turn
import ExtremeBalls.Cloud
import ExtremeBalls.Walk

/-! Omitting one anchor or one private point gives a simultaneous improvement. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

open Filter Topology
variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}
namespace Scale
variable (s : Scale n) {I : Finset V} {i : V}

lemma free_anchor (hi : #I=n) (hc : Iᶜ.Nonempty) (he : i ∈ I) :
    (∀ v ∈ I, v ≠ i → Ready (s.centre I) (-axis i) s.rho (axis v)) ∧
    (∀ j : Fan I, Ready (s.centre I) (-axis i) s.rho (s.point I j)) := by
  constructor
  · intro v hv hvi
    refine .inr ⟨s.anchor hi hv,?_⟩
    rw [s.toward_axis,inner_neg_right,inner_neg_right,axis_pair,if_neg hvi,ray_axis,if_pos he]
    linarith [s.cp]
  intro j
  refine .inr ⟨s.on_cloud hi hc j,?_⟩
  rw [s.toward_cloud,inner_neg_right,inner_neg_right,tip_axis j he,ray_axis,if_pos he]
  linarith [s.ap,s.cp]

lemma free_dir (hi : #I=n) (j : Fan I) {v : V} (hv : v ∈ I) {a : ℝ} (ha : 0 < a) :
    0 < ⟪axis v-s.centre I,turn I j+a • ray I⟫ := by
  rw [s.toward_axis,inner_add_right,inner_add_right,turn_zero hv,turn_flat,
    real_inner_smul_right,real_inner_smul_right,axis_ray,if_pos hv,ray_pair,hi]
  linarith [mul_pos ha s.shrink]

lemma free_cloud (hi : #I=n) (hc : Iᶜ.Nonempty) (j : Fan I) :
    ∃ u : Space V, (∀ i ∈ I, Ready (s.centre I) u s.rho (axis i)) ∧
      ∀ k : Fan I, k ≠ j → Ready (s.centre I) u s.rho (s.point I k) := by
  have ht : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ k : Fan I, k ≠ j →
      0 < ⟪s.point I k-s.centre I,turn I j+e • ray I⟫ := by
    rw [eventually_all]
    intro k
    rw [eventually_all]
    intro h
    have hy : 0 < ⟪s.point I k-s.centre I, turn I j⟫ := by
      rw [s.toward_cloud,turn_flat,mul_zero,sub_zero]
      exact mul_pos (half_pos s.ap) (turn_pos _ _ h)
    have ha : ContinuousAt (fun e : ℝ => ⟪s.point I k-s.centre I,turn I j+e • ray I⟫) 0 :=
      by fun_prop
    exact (ha.tendsto.eventually (eventually_gt_nhds (b:=0) (by simpa using hy))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a,hh,h⟩ := (ht.and eventually_mem_nhdsWithin).exists
  exact ⟨turn I j+a • ray I,fun i he => .inr ⟨s.anchor hi he,s.free_dir hi j he h⟩,
    fun k hk => .inr ⟨s.on_cloud hi hc k,hh k hk⟩⟩

end Scale

end ExtremeBalls
