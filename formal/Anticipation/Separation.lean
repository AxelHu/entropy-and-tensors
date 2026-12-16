import Anticipation.Iteration

/-! A strict gap depending on the law, not on the comparison exponent. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Metric MeasureTheory
variable {μ : Measure ℝ} [IsFiniteMeasure μ]


noncomputable def lowerRate (μ : Measure ℝ) := sSup {s : ℝ | MLow μ s}
noncomputable def upperRate (μ : Measure ℝ) := sInf {s : ℝ | MHigh μ s}

theorem zero_rate (μ : Measure ℝ) [IsFiniteMeasure μ] : MLow μ 0 := by
  refine ⟨le_rfl,1,by norm_num,?_⟩
  intro x _ r R _ h _
  rw [Real.rpow_zero,one_mul,one_mul]
  exact measureReal_mono (closedBall_subset_closedBall h)

theorem span_pos {k : ℕ} (hk : 2 ≤ k) : 0 < (span k : ℝ) := by
  exact_mod_cast (show 0 < span k by unfold span; omega)

noncomputable def floorGap (k : ℕ) : ℝ := dense k / (4*(span k : ℝ))
noncomputable def ceilGap (k : ℕ) : ℝ := ((span k : ℝ)+1) / (4*(span k : ℝ))

theorem gaps {k : ℕ} (hk : 2 ≤ k) : floorGap k < 1/4 ∧ 1/4 < ceilGap k := by
  have p := span_pos hk
  have q : (dense k : ℝ) < span k := by
    have h : k ≤ span k := Nat.le_add_right k _
    exact_mod_cast (show dense k < span k by unfold dense; omega)
  unfold floorGap ceilGap
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · rw [lt_div_iff₀ (by positivity)]
    linarith

theorem log_mono {a b : ℝ} (h : (2:ℝ)^a ≤ (2:ℝ)^b) : a ≤ b :=
  not_lt.mp (fun g => h.not_gt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) g))

theorem low_bound {k : ℕ} (hk : 2 ≤ k) (g : Narrow μ k)
    (h : μ.support ⊆ K) (hn : μ.support.Nonempty) {s : ℝ} (p : MLow μ s) :
    s ≤ floorGap k := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨x,rfl⟩ := h hz
  obtain ⟨C,hC,u⟩ := slow h p
  have hu := heavy_rate (by omega : 0 < k) g x (mass_pos h hz) hC u
  rw [rate_identity,← Real.rpow_natCast] at hu
  have hh := log_mono hu
  rw [floorGap,le_div_iff₀ (by have := span_pos hk; positivity)]
  linarith

theorem high_bound {k : ℕ} (hk : 2 ≤ k) (g : Narrow μ k)
    (h : μ.support = K) {s : ℝ} (p : MHigh μ s) :
    ceilGap k ≤ s := by
  obtain ⟨C,hC,u⟩ := fast h p
  let x : Stream := fun _ => false
  have hh : point x ∈ μ.support := h.symm ▸ in_K x
  have hu := light_rate (by omega : 0 < k) g x (mass_pos h.subset hh) hC u
  rw [rate_identity,← Real.rpow_natCast] at hu
  have hv := log_mono hu
  push_cast at hv
  rw [ceilGap,div_le_iff₀ (by have := span_pos hk; positivity)]
  linarith

theorem lower_strict (h : μ.support ⊆ K) (hn : μ.support.Nonempty) :
    lowerRate μ < 1/4 := by
  have ne : {s : ℝ | MLow μ s}.Nonempty := ⟨0,zero_rate μ⟩
  by_cases u : ∃ s, 0 < s ∧ MLow μ s
  · obtain ⟨s,p,g⟩ := u
    obtain ⟨_,_,hs⟩ := slow h g
    obtain ⟨k,hk,gk⟩ := narrow_of_slow p hs
    exact lt_of_le_of_lt (csSup_le ne (fun _ t => low_bound hk gk h hn t)) (gaps hk).1
  · have nn : ∀ t, MLow μ t → t ≤ 0 :=
      fun t g => not_lt.mp (fun a => u ⟨t,a,g⟩)
    exact lt_of_le_of_lt (csSup_le ne nn) (by norm_num)

theorem upper_strict (h : μ.support = K) (hn : ∃ s, MHigh μ s) :
    1/4 < upperRate μ := by
  have ne : {s : ℝ | MHigh μ s}.Nonempty := hn
  obtain ⟨s,p⟩ := hn
  obtain ⟨_,hC,hs⟩ := fast h p
  obtain ⟨k,hk,g⟩ := narrow_of_fast hC hs
  exact lt_of_lt_of_le (gaps hk).2 (le_csInf ne (fun _ t => high_bound hk g h t))

end Anticipation
