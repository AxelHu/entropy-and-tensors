import PlaneDiameter.Population

/-! The angle and radius forms, for any covering disk and all probability measures. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

open MeasureTheory
open scoped ENNReal

lemma defect_anti {q r : ℝ} (hp : 0<q) (h : q ≤ r) : defect r ≤ defect q := by
  have he := Real.arccos_le_arccos (one_div_le_one_div_of_le
    (show 0<2*q by positivity) (by linarith : 2*q ≤ 2*r))
  unfold defect
  linarith

lemma charge_disk {x : ι → ℂ} {p : ι → ℝ} {M r : ℝ} {c : ℂ}
    (ht : Tests) (hm : Limit reuleaux M) (hp : Law p) (hx : ∀ i j, dist (x i) (x j) ≤ 1)
    (hc : ∀ i, dist c (x i) ≤ r) :
    pair p (dm x) ≤ M - defect r/6000 := by
  letI := hp.inhabits
  obtain ⟨d,q,hq⟩ := least_disk hx
  obtain ⟨i,hi⟩ := hq.opt c
  have hd := hi.trans (hc i)
  rcases le_total q (1/2) with h|h
  · have hl := small_price ht (ref_price hm) hp (c:=d) (x:=x) (fun i => by linarith [hq.mem i])
    unfold defect
    linarith [Real.arccos_nonneg (1/(2*r)),Real.pi_lt_d2]
  obtain ⟨hu,_⟩ := stability ht hm hp hx hq h
  linarith [defect_anti (by linarith : 0<q) hd]

lemma circumference {r : ℝ} (hr : 1/2 ≤ r) : radius (beta (defect r)) = r := by
  have hp : 0<r := by linarith
  have h : beta (defect r) = Real.arccos (1/(2*r)) := by unfold beta defect; ring
  have h1 : 1/(2*r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h2 : -1 ≤ 1/(2*r) := by linarith [show 0<1/(2*r) by positivity]
  rw [radius,h, Real.cos_arccos h2 h1]
  field_simp

lemma angle_range {r : ℝ} (hr : 1/2 ≤ r) (hu : r ≤ 1/Real.sqrt 3) :
    defect r ∈ Icc (0:ℝ) π := by
  have h := radius_back (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from ⟨le_rfl,Real.pi_pos.le⟩)
  rw [beta,sub_zero,radius_circ] at h
  refine ⟨by linarith [defect_anti (by linarith : 0<r) hu],?_⟩
  unfold defect
  linarith [Real.arccos_nonneg (1/(2*r))]

theorem global_angle {X : Set ℂ} {M r : ℝ} {c : ℂ}
    (ht : Tests) (hm : Global reuleaux M)
    (hx : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (hc : ∀ x∈X, dist c x ≤ r) :
    Global X (M-defect r/6000) := by
  apply extend_limit hx
  exact fun _ hp x hv => charge_disk ht (atomic_limit hm) hp
    (fun i j => hx _ (hv i) _ (hv j)) (fun i => hc _ (hv i))

theorem global_diameter {X : Set ℂ} {M : ℝ}
    (ht : Tests) (hm : Global reuleaux M)
    (hx : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) : Global X M :=
  extend_limit hx fun _ hp x hv => diameter ht (atomic_limit hm) hp
    (x:=x) (fun i j => hx _ (hv i) _ (hv j))

theorem global_stability {X : Set ℂ} {M r : ℝ} {c : ℂ}
    (ht : Tests) (hm : Global reuleaux M)
    (hx : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (hc : ∀ x∈X, dist c x ≤ r) (hr : 1/2 ≤ r) (hu : r ≤ 1/Real.sqrt 3) :
    Global X (M-3/1000*(1/Real.sqrt 3 - r)) := by
  have he := radius_deficit (angle_range hr hu)
  rw [circumference hr] at he
  intro μ hμ ha
  linarith [global_angle ht hm hx hc μ hμ ha]
