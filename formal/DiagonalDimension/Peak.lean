import DiagonalDimension.Disperse
import DiagonalDimension.Tiles

/-! Optimal cells can be chosen as a function of the current scale alone. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω K : Type*} [Fintype I] [Fintype Ω]

variable (μ : Law Ω) (X : Ω → I → ℝ)

lemma best_exists : ∃ k : Ω → Ω, Fits X k ∧
    ∀ g : Ω → Ω, Fits X g → squares μ g X ≤ squares μ k X := by
  let S := univ.filter (fun k : Ω → Ω => Fits X k)
  have hs : S.Nonempty := ⟨id,mem_filter.mpr ⟨mem_univ _,by
    intro x y h i
    simp [show x=y from h]⟩⟩
  obtain ⟨k,hk,h⟩ := exists_max_image S (fun g => squares μ g X) hs
  exact ⟨k,(mem_filter.mp hk).2,fun g hg => h g (mem_filter.mpr ⟨mem_univ _,hg⟩)⟩

def best := (best_exists μ X).choose
def peak := squares μ (best μ X) X

lemma best_fits : Fits X (best μ X) := (best_exists μ X).choose_spec.1

lemma peak_ge (k : Ω → Ω) (h : Fits X k) : squares μ k X ≤ peak μ X :=
  (best_exists μ X).choose_spec.2 k h

lemma peak_nn : 0 ≤ peak μ X := squares_nn _ _ _

def occupancy (k : Ω → K) (x : Ω) := ∑ i, axisV (post μ k x) X i

lemma occupancy_mean (k : Ω → K) : mean μ (occupancy μ X k) = squares μ k X :=
  mean_sum μ univ (fun x i => axisV (post μ k x) X i)

lemma occupancy_nn (k : Ω → K) (x : Ω) : 0 ≤ occupancy μ X k x :=
  sum_nonneg fun _ _ => axisV_nn _ _ _

omit [Fintype I] in
lemma axis_cap {k : Ω → K} (h : Fits X k) {x : Ω} (hx : 0 < μ.p x) (i : I) :
    axisV (post μ k x) X i ≤ 1 := by
  let ρ := post μ k x
  refine (mean_le (indep ρ ρ) ?_).trans_eq (mean_const _ (1:ℝ))
  intro p hp
  have h1 := (post_pos μ k hx).mp ((maps_fst ρ ρ).positive hp)
  have h2 := (post_pos μ k hx).mp ((maps_snd ρ ρ).positive hp)
  have hh := h p.1 p.2 (h1.2.trans h2.2.symm) i
  exact (sq_le_one_iff_abs_le_one _).mpr hh

lemma occupancy_cap {k : Ω → K} (h : Fits X k) {x : Ω} (hx : 0 < μ.p x) :
    occupancy μ X k x ≤ (Fintype.card I:ℝ) :=
  (sum_le_sum fun i _ => axis_cap μ X h hx i).trans_eq (by simp)

lemma peak_le : peak μ X ≤ (Fintype.card I:ℝ) := by
  rw [peak,←occupancy_mean]
  exact (mean_le μ (fun _ hx => occupancy_cap μ X (best_fits μ X) hx)).trans_eq (mean_const _ _)

end DiagonalDimension
