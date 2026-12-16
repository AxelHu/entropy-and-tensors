import PeakPressure.Uniform

/-! The two pressure roots with only the strict opposite-drift case as input. No drift hypothesis at ties. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable [Fintype ι] [Nonempty ι] {L : Family ι} {K U : Set (ℝ × ℝ)} {R d : ℝ}

theorem meet (ha : ∀ i, 0 < L.A i) (hb : ∀ i, 0 < L.B i)
    (hr : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : L.continues K) (inK : L.closedUnder K)
    (hu : IsOpen U) (hit : (K ∩ U).Nonempty) (inU : L.closedUnder U) (hs : L.splits U)
    (opposite : slow L.A L.B K) (ht : transverse K d) :
    ∃ s₁ s₂ : ℝ,
      ∑ i, dy (-front L.A L.B s₁ i) = 1 ∧ ∑ i, dy (-back L.A L.B s₂ d i) = 1 ∧
      upper K (max s₁ s₂) ∧ lower K (max s₁ s₂) ∧
      ∀ s : ℝ, (∀ p : Law ι, score (p.avg L.A) (p.avg L.B) p.entropy d ≤ s) ↔ max s₁ s₂ ≤ s := by
  obtain ⟨_,_,_,hl,hu',hj,hlA,hlB,huA,huB,hJ⟩ := constants ha hb
  have ht' := sosc_test hlA hlB hl hj hJ hR cur inK hu hit inU hs ht.2.2.2 opposite
  exact matched cur hlB hl ha huA huB hu' (trans_cover ht) hr (row_ranges hR).2 hj hJ ht.1 ht'

theorem ordered (ha : ∀ i, 0 < L.A i) (hAB : ∀ i, L.A i ≤ L.B i)
    (hr : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : L.continues K) (inK : L.closedUnder K)
    (hu : IsOpen U) (hit : (K ∩ U).Nonempty) (inU : L.closedUnder U) (hs : L.splits U)
    (ht : transverse K d) :
    ∃ s : ℝ, ∑ i, dy (-back L.A L.B s d i) = 1 ∧ upper K s ∧ lower K s := by
  have hb : ∀ i, 0 < L.B i := fun i => (ha i).trans_le (hAB i)
  have hslow : slow L.A L.B K := by
    intro v hv hh
    have ht₀ : total L.A v ≤ total L.B v := by
      clear hv hh
      induction v with
      | nil => exact le_rfl
      | cons i w ih => exact add_le_add (hAB i) ih
    exact False.elim (hh.not_ge ht₀)
  obtain ⟨s₁,s₂,hf,hg,hup,hlo,_⟩ := meet ha hb hr hR cur inK hu hit inU hs hslow ht
  have hstrip := strip_limit (trans_cover ht) hr (row_ranges hR).2
  have hcap : s₂ ≤ 1+d := by
    by_contra! h
    have he : rich K (1+d) := ⟨_,h.trans_le (le_max_right _ _),hlo⟩
    exact not_rich (by linarith [ht.1]) hstrip he
  have hfront : ∑ i, dy (-front L.A L.B s₂ i) ≤ 1 := by
    refine (sum_le_sum fun i _ => dy_mono (neg_le_neg ?_)).trans hg.le
    exact (price_order s₂ d ht.1 hcap (L.A i) (L.B i)).2 (hAB i)
  have hm : max s₁ s₂ = s₂ :=
    le_antisymm ((roots ha hb hf hg).mp ⟨hfront,hg.le⟩) (le_max_right _ _)
  rw [hm] at hup hlo
  exact ⟨s₂,hg,hup,hlo⟩

end Family

end PeakPressure
