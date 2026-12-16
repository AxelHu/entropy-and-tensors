import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! The scale count of Section 7, in the form needed for either parity of shells. -/
namespace ProjectiveRenewal
open Finset

noncomputable def sums : List ℝ → Finset ℝ
  | [] => {0}
  | a :: u => sums u ∪ (sums u).image (a + ·)

theorem separated_sums (u : List ℝ) {b : ℝ} (hb : 0 < b)
    (h : u.Pairwise (fun a t => 2*t < a))
    (hpos : ∀ t ∈ u, 0 < t) (hmax : ∀ t ∈ u, 2*t < b) :
    (∀ v ∈ sums u, 0 ≤ v ∧ v < b) ∧ (sums u).card = 2^u.length := by
  induction u generalizing b with
  | nil => simp [sums, hb]
  | cons a u ih =>
    have ha := hpos a (by simp)
    have hab := hmax a (by simp)
    obtain ⟨hlo,hord⟩ := List.pairwise_cons.mp h
    obtain ⟨hc,hnum⟩ := ih ha hord (fun t ht => hpos t (by simp [ht])) hlo
    have hd : Disjoint (sums u) ((sums u).image (a + ·)) := by
      apply disjoint_left.mpr
      intro v hv hw
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
      linarith [(hc _ hv).2,(hc _ ht).1]
    rw [sums]
    constructor
    · intro v hv
      rcases mem_union.mp hv with hl | hr
      · exact ⟨(hc _ hl).1, by linarith [(hc _ hl).2]⟩
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
        constructor <;> linarith [(hc _ ht).1,(hc _ ht).2]
    · rw [card_union_of_disjoint hd, card_image_of_injective _ (add_right_injective a),
        hnum,List.length_cons,pow_succ]
      omega

/-- A coefficient list of length d with at most B choices per entry
bounds the number of represented decreasing scales, independent of depth. -/
theorem coefficient_budget {d B : ℕ} (u : List ℝ) {b : ℝ} (hb : 0 < b)
    (h : u.Pairwise (fun a t => 2*t < a))
    (hpos : ∀ t ∈ u, 0 < t) (hmax : ∀ t ∈ u, 2*t < b)
    (decode : (Fin d → Fin B) → ℝ)
    (hrep : ∀ x ∈ sums u, ∃ v, decode v = x) :
    2^u.length ≤ B^d := by
  have he : sums u ⊆ univ.image decode := by
    intro x hx
    obtain ⟨v,hv⟩ := hrep x hx
    exact mem_image.mpr ⟨v,mem_univ _,hv⟩
  have hi := (card_le_card he).trans card_image_le
  rw [(separated_sums u hb h hpos hmax).2] at hi
  simpa [Fintype.card_fun] using hi

end ProjectiveRenewal
