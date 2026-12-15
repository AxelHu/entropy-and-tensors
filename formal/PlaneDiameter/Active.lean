import PlaneDiameter.Sector

/-! An active enclosing-circle constraint lies on an outer arc; all other active constraints use inner arcs. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma outer_arc {k : Param} {θ : ℝ} {z : ℂ} (hb : phase (beta θ))
    (hz : ‖z‖ = radius (beta θ)) (hi : ∀ j, dist z (opposite k θ j) < 1) :
    z ∈ trace k θ := by
  obtain ⟨s,j,he,h1,h2⟩ := choose_sector k θ z
  have hx : radial s (beta θ) = z := by
    rw [radial,Complex.real_smul,← he,← hz]
    exact norm_mul_exp_arg_mul_I z
  have ha := miss (u:=angle k θ j) (s:=s) hb (by rw [hx]; exact hi j)
  have hb' := miss (u:=succeed k θ j) (s:=s) hb (by
    rw [hx,radial,succeed_dir]; exact hi (j+1))
  rw [abs_of_nonneg (sub_nonneg.mpr h1)] at ha
  rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hb'
  let a := angle k θ j + 2*beta θ
  let b := succeed k θ j - 2*beta θ
  have hl : a < s := by unfold a; linarith
  have hu : s < b := by unfold b; linarith
  let t := (s-a)/(b-a)
  have hp := sub_pos.mpr (hl.trans hu)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hl.le) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right hu.le _)⟩
  refine ⟨j,t,Or.inr ⟨ht,?_⟩⟩
  have hg : (1-t)*a+t*b=s := by
    unfold t
    field_simp
    ring
  have hg' : center j + π/3+outer k j t*θ = s := by
    calc
      _ = (1-t)*a+t*b := by unfold a b angle succeed beta outer; ring
      _ = _ := hg
  rw [yArc,hg',hx]

def barrier (k : Param) (θ : ℝ) (z : ℂ) :=
  max (‖z‖ - radius (beta θ))
    (max (dist z (opposite k θ 0)-1)
      (max (dist z (opposite k θ 1)-1) (dist z (opposite k θ 2)-1)))

lemma barrier_nonpos {k : Param} {θ : ℝ} {z : ℂ} :
    barrier k θ z ≤ 0 ↔ z ∈ body k θ := by
  simp only [barrier,max_le_iff,sub_nonpos,body,Set.mem_setOf_eq]
  exact ⟨fun h => ⟨h.1,fun j => by
    fin_cases j
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2⟩, fun h => ⟨h.1,h.2 0,h.2 1,h.2 2⟩⟩

lemma on_boundary {k : Param} {θ : ℝ} {z : ℂ}
    (hb : phase (beta θ)) (hp : 0 < beta θ) (hz : barrier k θ z = 0) :
    z ∈ trace k θ := by
  have hx := barrier_nonpos.mp hz.le
  change ‖z‖ ≤ radius (beta θ) ∧ _ at hx
  by_cases h : ∀ j, dist z (opposite k θ j) < 1
  · apply outer_arc hb _ h
    by_contra hn
    have hl : barrier k θ z < 0 := by
      simp only [barrier,max_lt_iff,sub_neg]
      exact ⟨hx.1.lt_of_ne hn,h 0,h 1,h 2⟩
    exact hl.ne hz
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact inner_arc hb hp hx.1 ((hx.2 j).antisymm hj)
