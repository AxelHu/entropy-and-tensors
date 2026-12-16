import ParabolicLayers.Average

/-! The law lies on bounded strips, at every word scale. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

open DiagonalDimension

lemma trn_bound (w : List Digit) (i : Bool) :
    0 ≤ D.trn w i ∧ D.trn w i ≤ 1 := by
  induction w with
  | nil => simp [DIFS.trn]
  | cons d w ih =>
    rw [DIFS.trn,Pi.add_apply,Pi.mul_apply]
    cases i
    · change 0 ≤ u d + (1/2) * D.trn w false ∧ u d + (1/2) * D.trn w false ≤ 1
      constructor <;> linarith [u_bounds d]
    · change 0 ≤ v d + (1/4) * D.trn w true ∧ v d + (1/4) * D.trn w true ≤ 1
      constructor <;> linarith [v_bounds d]

lemma code_bound (ω : ℕ → Digit) (i : Bool) :
    0 ≤ D.code ω i ∧ D.code ω i ≤ 1 := by
  have h := (D.code_limit ω).apply_nhds i
  exact ⟨ge_of_tendsto h (Eventually.of_forall fun _ => (trn_bound _ i).1),
    le_of_tendsto h (Eventually.of_forall fun _ => (trn_bound _ i).2)⟩

lemma strip : ∀ᵐ p ∂μ, (0 ≤ p.1 ∧ p.1 ≤ 1) ∧
    (0 ≤ (straight p).2 ∧ (straight p).2 ≤ 1) := by
  letI : MeasurableSpace Digit := ⊤
  letI : MeasurableSingletonClass Digit := ⟨fun _ => trivial⟩
  rw [μ,DIFS.selfAffine]
  apply (ae_map_iff chart_cont.measurable.aemeasurable (by
    dsimp [straight]
    measurability)).mpr
  apply (ae_map_iff D.code_meas.aemeasurable (by
    simp only [chart,straight_bend]
    dsimp [bend]
    measurability)).mpr
  apply Eventually.of_forall
  intro ω
  rw [chart,straight_bend]
  exact ⟨code_bound ω false,code_bound ω true⟩

lemma strip_consequence (p : Plane) (d : Digit)
    (h : (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ (straight p).2 ∧ (straight p).2 ≤ 1)) :
    (0 ≤ (branch d p).1 ∧ (branch d p).1 ≤ 1) ∧
    (0 ≤ (straight (branch d p)).2 ∧ (straight (branch d p)).2 ≤ 1) := by
  rw [conjugacy]
  change (0 ≤ p.1/2+u d ∧ p.1/2+u d ≤ 1) ∧
    (0 ≤ (straight p).2/4 + v d ∧ (straight p).2/4 + v d ≤ 1)
  constructor <;> constructor <;> linarith [u_bounds d,v_bounds d]

lemma propagate {P : Plane → Prop} (hm : MeasurableSet {p | P p}) (h : ∀ᵐ p ∂μ, P p)
    (d : Digit) : ∀ᵐ p ∂μ, P (branch d p) := by
  rw [ae_iff] at h ⊢
  let S := {p | ¬P p}
  have hs : μ.real S = 0 := (measureReal_eq_zero_iff).mpr h
  have hd := single_le_sum (f:=fun a => μ.real (branch a ⁻¹' S))
    (fun _ _ => measureReal_nonneg) (mem_univ d)
  rw [branch_sum S hm.compl,hs,mul_zero] at hd
  exact (measureReal_eq_zero_iff).mp (le_antisymm hd measureReal_nonneg)

end ParabolicLayers
