import PrefixColours.Rows

/-! Complete the table by permuting triples. The index shift at the end is only for convenience. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

noncomputable def partner (h i : ℕ) : ℕ :=
  if hp : h ∈ Ioc 0 (cut i) then (short_full hp).choose else 0

lemma partner_spec {h i : ℕ} (hp : h ∈ Ioc 0 (cut i)) :
    partner h i ∈ band i ∧ short i (partner h i) = h := by
  rw [partner, dif_pos hp]
  exact (short_full hp).choose_spec

lemma partner_short {i j : ℕ} (hj : j ∈ band i) :
    partner (short i j) i = j := by
  have hs := partner_spec (short_range hj)
  exact (short_fits i).1 hs.1 hj hs.2

noncomputable def star (i j : ℕ) : ℕ :=
  if i ∈ Ioc 0 (cut j) then partner i j
  else if j ∈ Ioc 0 (cut i) then partner j i
  else if j ∈ band i then short i j else i

lemma star_band {i j : ℕ} (hj : j ∈ band i) : star i j = short i j := by
  have h₀ := (mem_band.mp hj).1
  have h₁ := (mem_band.mp (band_symm hj)).1
  unfold star
  rw [if_neg (by rw [mem_Ioc]; omega), if_neg (by rw [mem_Ioc]; omega), if_pos hj]

lemma star_long {h i : ℕ} (hp : h ∈ Ioc 0 (cut i)) :
    star h i = partner h i ∧ star i h = partner h i := by
  have hhi := mem_Ioc.mp hp
  have hh := cut_lt hhi.1
  have hi : cut i < i := cut_lt (by
    by_contra! hi
    simp [show i = 0 by omega, cut,top] at hhi
    omega)
  have hnot : i ∉ Ioc 0 (cut h) := by rw [mem_Ioc]; omega
  simp only [star, if_pos hp, if_neg hnot, and_self]

lemma rotate {i j : ℕ} (hj : j ∈ band i) :
    star i (short i j) = j ∧ star j (short i j) = i := by
  constructor
  · rw [(star_long (short_range hj)).2, partner_short hj]
  · rw [short_symm hj, (star_long (short_range (band_symm hj))).2, partner_short (band_symm hj)]

private lemma alternatives {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    i ∈ Ioc 0 (cut j) ∨ j ∈ Ioc 0 (cut i) ∨ j ∈ band i ∨ (i = j ∧ star i j = i) := by
  by_cases h : i ∈ Ioc 0 (cut j)
  · exact Or.inl h
  right
  by_cases h' : j ∈ Ioc 0 (cut i)
  · exact Or.inl h'
  right
  by_cases hb : j ∈ band i
  · exact Or.inl hb
  right
  refine ⟨?_, by simp only [star, if_neg h, if_neg h', if_neg hb]⟩
  by_contra hn
  rw [mem_Ioc] at h h'
  exact hb (mem_band.mpr ⟨by omega,(band_iff hi).mpr (by omega),Or.inl (Ne.symm hn)⟩)

lemma star_symm {i j : ℕ} (hi : 0 < i) (hj : 0 < j) : star i j = star j i := by
  rcases alternatives hi hj with h|h|h|h
  · exact (star_long h).1.trans (star_long h).2.symm
  · exact (star_long h).2.trans (star_long h).1.symm
  · rw [star_band h, star_band (band_symm h), short_symm h]
  · rw [h.1]

lemma star_cancel {i j : ℕ} (hi : 0 < i) (hj : 0 < j) : star i (star i j) = j := by
  rcases alternatives hi hj with h|h|h|h
  · obtain ⟨ha,hb⟩ := partner_spec h
    rw [(star_long h).1, star_symm hi (band_pos ha)]
    exact (congrArg (star (partner i j)) hb.symm).trans (rotate ha).2
  · obtain ⟨ha,hb⟩ := partner_spec h
    rw [(star_long h).2, star_band ha, hb]
  · rw [star_band h, (rotate h).1]
  · rw [h.2, ← h.1]
    exact h.1.symm ▸ h.2

lemma star_range {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    0 < star i j ∧ star i j ≤ top (max i j) := by
  rcases alternatives hi hj with h|h|h|h
  · have ha := (partner_spec h).1
    rw [(star_long h).1]
    exact ⟨band_pos ha, (mem_band.mp ha).2.1.trans (top_mono (le_max_right i j))⟩
  · have ha := (partner_spec h).1
    rw [(star_long h).2]
    exact ⟨band_pos ha, (mem_band.mp ha).2.1.trans (top_mono (le_max_left i j))⟩
  · have ha := mem_Ioc.mp (short_range h)
    rw [star_band h]
    exact ⟨ha.1, ((ha.2.trans (cut_lt hi).le).trans (le_top i)).trans
      (top_mono (le_max_left i j))⟩
  · rw [h.2]
    exact ⟨hi,(le_top i).trans (top_mono (le_max_left i j))⟩

noncomputable def colour (i j : ℕ) := star (i+1) (j+1) - 1

lemma colour_symm (i j : ℕ) : colour i j = colour j i := by
  unfold colour
  rw [star_symm (Nat.succ_pos i) (Nat.succ_pos j)]

lemma colour_cancel (i j : ℕ) : colour i (colour i j) = j := by
  have hp := (star_range (Nat.succ_pos i) (Nat.succ_pos j)).1
  unfold colour
  rw [Nat.sub_add_cancel hp, star_cancel (Nat.succ_pos i) (Nat.succ_pos j)]
  omega

lemma colour_row (i : ℕ) : Function.Injective (colour i) :=
  Function.LeftInverse.injective (colour_cancel i)

lemma colour_bound {n i j : ℕ} (hi : i < n) (hj : j < n) :
    colour i j < Nat.sqrt (2 * n ^ 2) := by
  obtain ⟨hp, hq⟩ := star_range (Nat.succ_pos i) (Nat.succ_pos j)
  have hh := hq.trans (top_mono (show max (i + 1) (j + 1) ≤ n by omega))
  change star (Nat.succ i) (Nat.succ j) - 1 < top n
  omega

end PrefixColours
