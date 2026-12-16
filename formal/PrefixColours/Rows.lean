import PrefixColours.Palette

/-! Construct the band table. Each positive row uses every label up to its cut once. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

lemma exists_row {T : Table} {i : ℕ} (h : ∀ k < i, Fits T k (T k)) :
    ∃ f, Fits T i f := by
  let P (j : ↥(band i)) := palette T i j.val
  have H (S : Finset ↥(band i)) : #S ≤ #(S.biUnion P) := by
    let U : Finset ℕ := S.image Subtype.val
    have hu : U ⊆ band i := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact j.property
    rw [← card_image_of_injective S (Subtype.val_injective (p := fun j => j ∈ band i))]
    exact (hall h U hu).trans (card_le_card (by
      intro x hx
      obtain ⟨a, ha, ha'⟩ := mem_biUnion.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨j, hj, ha'⟩))
  obtain ⟨g, hg, hp⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp H
  refine ⟨fun j => if h : j ∈ band i then g ⟨j,h⟩ else 0, ?_, ?_⟩
  · intro j hj k hk he
    simp only [dif_pos (show j ∈ band i from hj), dif_pos (show k ∈ band i from hk)] at he
    exact congrArg Subtype.val (hg he)
  · intro j hj
    simp only [dif_pos hj]
    exact hp ⟨j,hj⟩

lemma fits_congr {T U : Table} {i : ℕ} {f : ℕ → ℕ}
    (he : ∀ k < i, T k = U k) (h : Fits T i f) : Fits U i f := by
  refine ⟨h.1, fun j hj => ?_⟩
  have h₀ := h.2 j hj
  unfold palette at *
  by_cases hj' : j < i
  · simpa only [if_pos hj', ← he j hj'] using h₀
  have him : (Ioo (cut j) i).image (fun k => T k j) =
      (Ioo (cut j) i).image (fun k => U k j) :=
    image_congr (fun k hk => congrFun (he k (mem_Ioo.mp hk).2) j)
  rw [if_neg hj', him] at h₀
  rwa [if_neg hj']

open Classical in
noncomputable def nextRow (i : ℕ) (T : Table) : ℕ → ℕ :=
  if h : ∃ f, Fits T i f then h.choose else fun _ => 0

noncomputable def short (i : ℕ) : ℕ → ℕ :=
  nextRow i (fun k => if _ : k < i then short k else fun _ => 0)
termination_by i

lemma short_fits (i : ℕ) : Fits short i (short i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let T : Table := fun k => if _ : k < i then short k else fun _ => 0
    have he : ∀ k < i, T k = short k := by intro k hk; simp [T,hk]
    have hp : ∀ k < i, Fits T k (T k) := by
      intro k hk
      rw [he k hk]
      exact fits_congr (fun l hl => (he l (hl.trans hk)).symm) (ih k hk)
    have hn : Fits T i (nextRow i T) := by
      have hh := exists_row hp
      unfold nextRow
      rw [dif_pos hh]
      exact hh.choose_spec
    apply fits_congr he
    rwa [show short i = nextRow i T by rw [short]]

lemma short_symm {i j : ℕ} (h : j ∈ band i) : short i j = short j i := by
  rcases lt_trichotomy j i with hj | hj | hj
  · have := (short_fits i).2 j h
    simpa [palette,hj] using this
  · rw [hj]
  · have := (short_fits j).2 i (band_symm h)
    exact (show short j i = short i j by simpa [palette,hj] using this).symm

lemma short_range {i j : ℕ} (h : j ∈ band i) :
    short i j ∈ Ioc 0 (cut i) := by
  have fwd {a b : ℕ} (ha : b ∈ band a) (hle : a ≤ b) :
      short a b ∈ Ioc 0 (cut a) := by
    have h₀ := (short_fits a).2 b ha
    rw [palette, if_neg (not_lt.mpr hle)] at h₀
    split at h₀
    · exact h₀
    · exact (mem_sdiff.mp h₀).1
  rcases le_total i j with hij | hij
  · exact fwd h hij
  rw [short_symm h]
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp (fwd (band_symm h) hij)).1,
    (mem_Ioc.mp (fwd (band_symm h) hij)).2.trans (cut_mono hij)⟩

lemma short_full {i h : ℕ} (hh : h ∈ Ioc 0 (cut i)) :
    ∃ j ∈ band i, short i j = h := by
  have hi : 0 < i := by
    by_contra! hx
    have hh' := mem_Ioc.mp hh
    simp [show i = 0 by omega, cut,top] at hh'
    omega
  have he : (band i).image (short i) = Ioc 0 (cut i) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      exact short_range hj
    · rw [card_image_of_injOn (short_fits i).1, band_card hi, Nat.card_Ioc]
      omega
  exact mem_image.mp (he.symm ▸ hh)

end PrefixColours
