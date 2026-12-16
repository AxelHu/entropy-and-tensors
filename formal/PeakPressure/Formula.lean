import PeakPressure.Intrinsic

/-! End-to-end ordered SOSC formula and the mixed-drift implication, at all real scales. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable {L : Family ι} {K U : Set (ℝ × ℝ)} {R d : ℝ}

theorem pow_back (L : Family ι) (s d : ℝ) (i : ι) :
    |L.a i| ^ d * |L.b i| ^ (s-d) = dy (-back L.A L.B s d i) := by
  rw [L.ratioA,L.ratioB]
  unfold dy
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  unfold back
  congr 1
  ring

variable [Fintype ι] [Nonempty ι]

theorem ordered_formula (ha : ∀ i, 0 < L.A i) (hAB : ∀ i, L.A i ≤ L.B i)
    (hr : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : L.continues K) (inK : L.closedUnder K)
    (hu : IsOpen U) (hit : (K ∩ U).Nonempty) (inU : L.closedUnder U) (hs : L.splits U) :
    ∃ d s : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ dimension K thin d ∧ dimension K separated s ∧
      ∀ t : ℝ, (∑ i, |L.a i|^d * |L.b i|^(t-d) = 1) ↔ t = s := by
  have hK := hit.mono Set.inter_subset_left
  have hb : ∀ i, 0 < L.B i := fun i => (ha i).trans_le (hAB i)
  obtain ⟨d,h⟩ := quot ha hb hK hr hR cur inK
  obtain ⟨s,hg,hup,hlo⟩ := ordered ha hAB hr hR cur inK hu hit inU hs h
  refine ⟨d,s,h.1,h.2.1,quotient_dimension h,real_dimension hK hup hlo,?_⟩
  have h₀ := fun {x y : ℝ} => price_test (P:=fun t => back L.A L.B t d) (s:=x) (t:=y)
    (fun _ _ h => back_strict L.A d hb h)
  intro t
  simp only [pow_back]
  exact ⟨fun ht => le_antisymm ((h₀ ht).mp hg.le) ((h₀ hg).mp ht.le), fun he => he ▸ hg⟩

theorem mixed_formula (ha : ∀ i, 0 < L.A i) (hb : ∀ i, 0 < L.B i)
    (hr : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : L.continues K) (inK : L.closedUnder K)
    (hu : IsOpen U) (hit : (K ∩ U).Nonempty) (inU : L.closedUnder U) (hs : L.splits U)
    (opposite : slow L.A L.B K) :
    ∃ d s₁ s₂ : ℝ, dimension K thin d ∧
      ∑ i, dy (-front L.A L.B s₁ i) = 1 ∧ ∑ i, dy (-back L.A L.B s₂ d i) = 1 ∧
      dimension K separated (max s₁ s₂) ∧
      ∀ s : ℝ, (∀ p : Law ι, score (p.avg L.A) (p.avg L.B) p.entropy d ≤ s) ↔ max s₁ s₂ ≤ s := by
  have hK := hit.mono Set.inter_subset_left
  obtain ⟨d,h⟩ := quot ha hb hK hr hR cur inK
  obtain ⟨s₁,s₂,h₁,h₂,hup,hlo,h₃⟩ := meet ha hb hr hR cur inK hu hit inU hs opposite h
  exact ⟨d,s₁,s₂,quotient_dimension h,h₁,h₂,real_dimension hK hup hlo,h₃⟩

end Family

end PeakPressure
