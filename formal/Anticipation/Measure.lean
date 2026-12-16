import Anticipation.Dimensions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support

/-! Uniform mass comparison at support centres; no doubling assumption on the lower side. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Metric MeasureTheory
variable {μ : Measure ℝ} [IsFiniteMeasure μ]


def MLow (μ : Measure ℝ) (s : ℝ) : Prop := 0 ≤ s ∧ ∃ C : ℝ, 0 < C ∧
  ∀ x ∈ μ.support, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
  (R/r)^s * μ.real (closedBall x r) ≤ C * μ.real (closedBall x R)

def MHigh (μ : Measure ℝ) (s : ℝ) : Prop := 0 ≤ s ∧ ∃ C : ℝ, 0 < C ∧
  ∀ x ∈ μ.support, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
  μ.real (closedBall x R) ≤ C * (R/r)^s * μ.real (closedBall x r)

noncomputable def mass (μ : Measure ℝ) (x : Stream) (a : ℕ) := μ.real (tube x a)

theorem mass_nonneg (μ : Measure ℝ) (x : Stream) (a : ℕ) :
    0 ≤ mass μ x a := measureReal_nonneg

theorem mass_mono {x y : Stream} {a b : ℕ} (h : Same y x a) (g : a ≤ b) :
    mass μ y b ≤ mass μ x a :=
  measureReal_mono (tube_sub h g)

theorem mass_eq {x y : Stream} {a : ℕ} (h : Same y x a) :
    mass μ y a = mass μ x a :=
  le_antisymm (mass_mono h le_rfl) (mass_mono h.symm le_rfl)

omit [IsFiniteMeasure μ] in
theorem mass_ball (h : μ.support ⊆ K) (x : Stream) (a : ℕ) :
    mass μ x a = μ.real (closedBall (point x) (scale a)) := by
  apply measureReal_congr
  have ha : ∀ᵐ z ∂μ, z ∈ μ.support := ae_iff.mpr Measure.measure_compl_support
  exact ha.mono (fun z hz => propext (and_iff_right (h hz)))

theorem mass_pos (h : μ.support ⊆ K) {x : Stream} (hx : point x ∈ μ.support)
    (a : ℕ) : 0 < mass μ x a := by
  rw [mass_ball h]
  exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hx _
    (closedBall_mem_nhds _ (scale_pos _))).ne' (by finiteness)

theorem mass_center {x : Stream} {a : ℕ} (hp : 0 < mass μ x a) :
    ∃ y, point y ∈ μ.support ∧ Same y x a := by
  by_contra g
  have h : tube x a ⊆ μ.supportᶜ := by
    intro z hz
    obtain ⟨w,rfl,hw⟩ := in_tube hz
    exact fun hn => g ⟨w,hn,hw⟩
  exact hp.ne' ((measureReal_eq_zero_iff).mpr
    (measure_mono_null h Measure.measure_compl_support))

def Slow (μ : Measure ℝ) (s C : ℝ) : Prop :=
  ∀ (x : Stream) (a n : ℕ),
    ((16:ℝ)^n)^s * mass μ x (a+n) ≤ C * mass μ x a

def Fast (μ : Measure ℝ) (s C : ℝ) : Prop :=
  ∀ (x : Stream) (a n : ℕ),
    mass μ x a ≤ C * ((16:ℝ)^n)^s * mass μ x (a+n)

theorem slow (h : μ.support ⊆ K) {s : ℝ} (hs : MLow μ s) :
    ∃ C : ℝ, 0 < C ∧ Slow μ s C := by
  obtain ⟨_,C,hC,g⟩ := hs
  refine ⟨C,hC,?_⟩
  intro x a n
  by_cases h0 : 0 < mass μ x (a+n)
  · obtain ⟨y,hy,p⟩ := mass_center h0
    have q := g _ hy _ _ (scale_pos (a+n)) (smaller (Nat.le_add_right a n))
      ((smaller (Nat.zero_le a)).trans scale_zero.le)
    rw [ratio,← mass_ball h,← mass_ball h,mass_eq p,mass_eq (p.weaken (Nat.le_add_right _ _))] at q
    exact q
  · rw [le_antisymm (not_lt.mp h0) (mass_nonneg _ _ _),mul_zero]
    exact mul_nonneg hC.le (mass_nonneg _ _ _)

omit [IsFiniteMeasure μ] in
theorem fast (h : μ.support = K) {s : ℝ} (hs : MHigh μ s) :
    ∃ C : ℝ, 0 < C ∧ Fast μ s C := by
  obtain ⟨_,C,hC,g⟩ := hs
  refine ⟨C,hC,?_⟩
  intro x a n
  rw [mass_ball h.subset,mass_ball h.subset,← ratio]
  exact g _ (h.symm ▸ in_K x) _ _ (scale_pos _) (smaller (Nat.le_add_right _ _))
    ((smaller (Nat.zero_le _)).trans scale_zero.le)

end Anticipation
