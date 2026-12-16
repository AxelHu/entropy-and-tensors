import PeakPressure.Decay

/-! Existence of a uniform buffer, from the strong open set condition. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

open Filter

theorem fade {l : ℝ} (hl : 0 < l) (R J : ℝ) :
    Tendsto (fun n : ℕ => (1+(n:ℝ)*J)*R*(dy (-l))^n) atTop (nhds 0) := by
  have ht : dy (-l) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hl)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (dy_pos _).le ht).mul_const R
  have h' := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (dy_pos _).le ht).mul_const (J*R)
  have h'' := h.add h'
  simp only [zero_mul,zero_add,pow_one] at h''
  apply Tendsto.congr _ h''
  intro n
  ring

namespace Family
variable {L : Family ι} {l R J : ℝ} {K U : Set (ℝ × ℝ)}

theorem find_marker (ha : ∀ i, l ≤ L.A i) (hb : ∀ i, l ≤ L.B i) (hl : 0 < l)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : L.continues K) (hu : IsOpen U) (hit : (K ∩ U).Nonempty) :
    ∃ H : List ι, ∃ g : ℝ, 0 < g ∧ L.marker K U H g := by
  obtain ⟨p,hp,hpu⟩ := hit
  obtain ⟨ε,he,hm⟩ := Metric.isOpen_iff.mp hu p hpu
  obtain ⟨m,ht⟩ := ((fade hl R J).eventually_lt_const (half_pos he)).exists
  obtain ⟨H,hH,q,hq,eq⟩ := continuation cur p hp m
  refine ⟨H,ε/2,half_pos he,?_⟩
  intro x hx z hz
  have h1 := decay ha hb hj hJ (hR x hx q hq) H
  rw [hH, ← eq] at h1
  apply hm
  rw [Metric.mem_ball]
  exact (dist_triangle _ (L.draw H x) _).trans_lt
    (by rw [dist_comm z]; linarith [h1.trans_lt ht])

end Family

end PeakPressure
