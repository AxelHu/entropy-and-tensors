import PeakPressure.Budget

/-! A uniform finite-scale two-price bound on packings, with no assumption on overlaps. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable {L : Family ι} {K : Set (ℝ × ℝ)} {s n J R l U d C : ℝ} {k : ℕ}

def usable (L : Family ι) (s n U : ℝ) (k : ℕ) (w : List ι × List ι) : Prop :=
  let u := w.1 ++ w.2
  u.length ≤ k ∧ L.terminal s n U u ∧
  peak L.A L.B u = total L.A w.1 + total L.B w.2

section
variable [Fintype ι] [DecidableEq ι]

theorem address (cur : L.continues K) (hl : ∀ i, l ≤ L.B i)
    (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U) (hu : 0 ≤ U)
    (hn0 : 0 ≤ n) (hn : n ≤ (k:ℝ)*l) (s : ℝ) (p : ℝ × ℝ) (hp : p ∈ K) :
    ∃ w ∈ (words ι k) ×ˢ (words ι k),
      L.usable s n U k w ∧ L.span K (w.1++w.2) p := by
  obtain ⟨u,hk,hw,hc⟩ := stop cur hl ha hb hu k hn0 hn s p hp
  obtain ⟨v,z,rfl,e⟩ := attain L.A L.B u
  refine ⟨(v,z), ?_, ⟨hk,hw,e⟩,hc⟩
  rw [List.length_append] at hk
  simp only [mem_product, mem_words]
  omega
end

variable [Fintype ι]

theorem peak_bound (cur : L.continues K) (hl : ∀ i, l ≤ L.B i)
    (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U) (hu : 0 ≤ U)
    (hn0 : 0 ≤ n) (hn : n ≤ (k:ℝ)*l)
    (cover : profile K d C) (r : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R) (c : 0 ≤ C) (hs : 0 ≤ s)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hf : ∑ i, dy (-front L.A L.B s i) ≤ 1)
    (hg : ∑ i, dy (-back L.A L.B s d i) ≤ 1)
    {P : Finset (ℝ × ℝ)} (hp : separated P n) (hK : ∀ p ∈ P, p ∈ K) :
    (P.card:ℝ) ≤ C * (R+(k:ℝ)*J+1) * dy (s*(n+U)) * ((k:ℝ)+1)^2 := by
  classical
  let T : List ι × List ι → Finset (ℝ × ℝ) :=
    fun w => P.filter fun p => L.usable s n U k w ∧ L.span K (w.1++w.2) p
  let b := C * (R+(k:ℝ)*J+1) * dy (s*(n+U))
  have hb' : 0 ≤ b := mul_nonneg (by positivity) (dy_pos _).le
  let F := (words ι k) ×ˢ (words ι k)
  have cover' : ∀ p ∈ P, ∃ w ∈ F, p ∈ T w := by
    intro p hm
    obtain ⟨w,hw,he⟩ := address cur hl ha hb hu hn0 hn s p (hK p hm)
    exact ⟨w,hw,mem_filter.mpr ⟨hm,he⟩⟩
  have cost : ∀ w ∈ F, ((T w).card:ℝ) ≤ b * L.charge s d w.1 w.2 := by
    intro w _
    by_cases had : (T w).Nonempty
    · obtain ⟨p,hm⟩ := had
      obtain ⟨hk,hw,e⟩ := (mem_filter.mp hm).2.1
      refine split_budget cover r hR c hs hw e hj hJ hk ?_ ?_
      · intro p g q f
        exact hp p (mem_filter.mp g).1 q (mem_filter.mp f).1
      · intro p g
        exact (mem_filter.mp g).2.2
    · rw [not_nonempty_iff_eq_empty.mp had, card_empty, Nat.cast_zero]
      exact mul_nonneg hb' (dy_pos _).le
  refine (count_cover _ cover' cost).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (mass_pair hf hg k) hb'

end Family

end PeakPressure
