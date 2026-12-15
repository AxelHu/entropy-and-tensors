import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The smallest heavy closed ball and the far points at any centre. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [MetricSpace E]

def near (A : Finset E) (z : E) (r : ℝ) := A.filter fun x => dist x z ≤ r

def far (A : Finset E) (z : E) (r : ℝ) := A.filter fun x => r ≤ dist x z

def separated (A : Finset E) (ρ : ℝ) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ρ ≤ dist x y

lemma radius {A : Finset E} {ρ : ℝ} (ha : 1 < #A) (hp : separated A ρ) :
    ∃ r > (0:ℝ), ρ ≤ r ∧ (∃ z ∈ A, #A < 2 * #(near A z r)) ∧
         ∀ z ∈ A, #A ≤ 2 * #(far A z r) := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  let U := (A ×ˢ A).filter (fun q => #A < 2 * #(near A q.2 (dist q.1 q.2)))
  have hn : U.Nonempty := by
    obtain ⟨z,hz⟩ := id hA
    obtain ⟨x,hx,hm⟩ := exists_max_image A (fun x => dist x z) hA
    have hh : near A z (dist x z) = A := filter_true_of_mem hm
    exact ⟨(x,z),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,by dsimp; rw [hh]; omega⟩⟩
  obtain ⟨⟨x,z⟩,hu,hm⟩ := exists_min_image U (fun q => dist q.1 q.2) hn
  obtain ⟨h,hlarge⟩ := mem_filter.mp hu
  obtain ⟨hx,hz⟩ := mem_product.mp h
  have hne : x ≠ z := by
    intro he
    have hsub : near A z (dist x z) ⊆ {z} := by
      intro a ha'
      have hh := (mem_filter.mp ha').2
      rw [he,dist_self,dist_le_zero] at hh
      exact mem_singleton.mpr hh
    have h1 := card_le_card hsub
    rw [card_singleton] at h1
    change #A < 2 * #(near A z (dist x z)) at hlarge
    omega
  refine ⟨dist x z,dist_pos.mpr hne,hp _ hx _ hz hne,⟨z,hz,hlarge⟩,?_⟩
  intro y hy
  let W := A.filter fun t => ¬dist x z ≤ dist t y
  have hW : W.Nonempty := ⟨y,mem_filter.mpr ⟨hy,by
    rw [dist_self]; exact not_le_of_gt (dist_pos.mpr hne)⟩⟩
  obtain ⟨b,hb,hbmax⟩ := exists_max_image W (fun t => dist t y) hW
  have hsmall : 2 * #(near A y (dist b y)) ≤ #A := by
    by_contra! hf
    have hc := hm (b,y) (mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_filter.mp hb).1,hy⟩,hf⟩)
    exact (mem_filter.mp hb).2 hc
  have hs : W ⊆ near A y (dist b y) := fun t ht =>
    mem_filter.mpr ⟨(mem_filter.mp ht).1,hbmax _ ht⟩
  have hsum : #(far A y (dist x z)) + #W = #A :=
    card_filter_add_card_filter_not (fun t => dist x z ≤ dist t y)
  have hle := card_le_card hs
  omega

end AdditiveGrowth
