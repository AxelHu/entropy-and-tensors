import PeakPressure.Roots
import PeakPressure.Strip

/-! The peak upper estimate follows from the variational test even without the open set condition. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable [Fintype ι] {L : Family ι} {K : Set (ℝ × ℝ)} {s J R l U d : ℝ}

theorem variational_upper (cur : L.continues K) (hl : ∀ i, l ≤ L.B i) (hl0 : 0 < l)
    (ha0 : ∀ i, 0 ≤ L.A i) (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U) (hu : 0 ≤ U)
    (cover : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ profile K (d+e) C)
    (r : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hv : ∀ p : Law ι, score (p.avg L.A) (p.avg L.B) p.entropy d ≤ s) :
    upper K s := by
  rcases le_total s (1+d) with h|h
  · have hf := (variational (fun i => hl0.trans_le (hl i)) hd h).mp hv
    exact upper_bound cur hl hl0 ha0 ha hb hu cover r hR hs hj hJ hf.1 hf.2
  · exact fun _ ht => strip_limit cover r hR _ (h.trans_lt ht)

theorem root_upper [Nonempty ι] (cur : L.continues K)
    (hl : ∀ i, l ≤ L.B i) (hl0 : 0 < l)
    (ha0 : ∀ i, 0 < L.A i) (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U) (hu : 0 ≤ U)
    (cover : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ profile K (d+e) C)
    (r : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    {s₁ s₂ : ℝ} (hs : 0 ≤ max s₁ s₂)
    (hf : ∑ i, dy (-front L.A L.B s₁ i) = 1)
    (hg : ∑ i, dy (-back L.A L.B s₂ d i) = 1) :
    upper K (max s₁ s₂) := by
  have hh := (roots ha0 (fun i => hl0.trans_le (hl i)) hf hg).mpr (le_refl _)
  exact upper_bound cur hl hl0 (fun i => (ha0 i).le) ha hb hu cover r hR hs hj hJ hh.1 hh.2

end Family

end PeakPressure
