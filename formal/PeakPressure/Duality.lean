import PeakPressure.Upper
import PeakPressure.Exist

/-! A dual characterization: all block tests suffice, with no preassigned value for either root. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable [Fintype ι] [Nonempty ι] {L : Family ι} {K : Set (ℝ × ℝ)} {J R l U d : ℝ}

theorem matched (cur : L.continues K)
    (hl : ∀ i, l ≤ L.B i) (hl0 : 0 < l)
    (ha0 : ∀ i, 0 < L.A i) (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U) (hu : 0 ≤ U)
    (cover : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ profile K (d+e) C)
    (r : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hd : 0 ≤ d) (ht : test L.A L.B K d) :
    ∃ s₁ s₂ : ℝ,
      ∑ i, dy (-front L.A L.B s₁ i) = 1 ∧ ∑ i, dy (-back L.A L.B s₂ d i) = 1 ∧
      upper K (max s₁ s₂) ∧ lower K (max s₁ s₂) ∧
      ∀ s : ℝ, (∀ p : Law ι, score (p.avg L.A) (p.avg L.B) p.entropy d ≤ s) ↔ max s₁ s₂ ≤ s := by
  have hc : ∀ i, 0 < L.B i := fun i => hl0.trans_le (hl i)
  obtain ⟨s₁,s₂,h0,h1,hf,hg⟩ := root_pair ha0 hc hd ht (strip_limit cover r hR)
  refine ⟨s₁,s₂,hf,hg,root_upper cur hl hl0 ha0 ha hb hu cover r hR hj hJ h0 hf hg,?_,
    fun _ => variational_roots ha0 hc hd hf hg fun p => (roots_bound ha0 hc hf hg p).trans h1⟩
  intro t ht0 hlt
  obtain ⟨_,h,hw⟩ := witness ht hc hd (hlt.le.trans h1)
    (fun e => hlt.not_ge ((roots ha0 hc hf hg).mp e))
  exact hw t ht0 h

end Family

end PeakPressure
