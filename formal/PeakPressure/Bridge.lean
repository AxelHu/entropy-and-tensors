import PeakPressure.Duality

/-! It suffices to supply only the strict horizontal-fast block lower bound when a feasible open set meets the attractor. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

/-- Strict vertical-slow test, with no dependence on any projected dimension. -/
def slow (a b : ι → ℝ) (K : Set (ℝ × ℝ)) : Prop :=
  ∀ (v : List ι), v ≠ [] → total b v < total a v →
    ∀ W : Finset (List ι), (∀ w ∈ W, w.Perm v) →
    ∀ h : ℝ, dy h ≤ (W.card:ℝ) →
      lower K (min (h / total b v) (1 + (h-total b v) / total a v))

theorem exact_score {A B h d : ℝ} (hA : A ≤ B) (hb : 0 < B) :
    score A B h d = (h+d*(B-A))/B := by
  rcases hA.eq_or_lt with e|e
  · subst B
    have hid : 1 + (h-A)/A = h/A := by
      field_simp
      ring
    simp [score,hid]
  · simp [score,not_le.mpr e]

theorem ample_limit {K : Set (ℝ × ℝ)} {A B h d : ℝ} (hA : A ≤ B) (hb : 0 < B)
    (hx : ∀ e : ℝ, 0 < e → ∃ u : ℝ, 0 ≤ u ∧ d-e ≤ u ∧ ample K u)
    (hl : ∀ u : ℝ, 0 ≤ u → ample K u → lower K ((h+u*(B-A))/B)) :
    lower K (score A B h d) := by
  rw [exact_score hA hb]
  intro t ht he
  let e := (h+d*(B-A)-t*B)/(1+(B-A))
  have h₁ : 0 < 1+(B-A) := by linarith
  have h₂ : 0 < e := div_pos (sub_pos.mpr ((lt_div_iff₀ hb).mp he)) h₁
  obtain ⟨u,hu,hd,hk⟩ := hx e h₂
  refine hl u hu hk t ht ((lt_div_iff₀ hb).mpr ?_)
  have h₃ : e*(1+(B-A)) = h+d*(B-A)-t*B := div_mul_cancel₀ _ h₁.ne'
  linarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hA)]

namespace Family
variable {L : Family ι} {K U : Set (ℝ × ℝ)} {l d J R : ℝ}

theorem sosc_test (ha : ∀ i, l ≤ L.A i) (hb : ∀ i, l ≤ L.B i) (hl : 0 < l)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : L.continues K) (inK : L.closedUnder K)
    (hu : IsOpen U) (hit : (K ∩ U).Nonempty) (inU : L.closedUnder U) (hs : L.splits U)
    (hx : ∀ e : ℝ, 0 < e → ∃ u : ℝ, 0 ≤ u ∧ d-e ≤ u ∧ ample K u)
    (ht : slow L.A L.B K) : test L.A L.B K d := by
  intro v hv W hw h hh
  rcases lt_or_ge (total L.B v) (total L.A v) with hL|hL
  · rw [score, if_pos hL.le]
    exact ht v hv hL W hw h hh
  have hB := total_pos (fun i => hl.trans_le (hb i)) hv
  refine ample_limit hL hB hx ?_
  intro u hu' hK
  exact sosc_lower (k:=v.length) ha hb hl hj hJ hR cur inK hu hit inU hs
    W (fun w hW => ⟨(hw w hW).length_eq,total_perm _ (hw w hW),total_perm _ (hw w hW)⟩)
    hL hB hh hu' hK

end Family

end PeakPressure
