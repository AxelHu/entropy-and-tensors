import PrefixColours.Band
import Mathlib.Data.Finset.Max

/-! Lists for the next row. A greedy capacity check, stated as Hall's condition. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

abbrev Table := ℕ → ℕ → ℕ

def palette (T : Table) (i j : ℕ) : Finset ℕ :=
  if j < i then {T j i}
  else if i = j then Ioc 0 (cut i)
  else Ioc 0 (cut i) \ (Ioo (cut j) i).image (fun k => T k j)

def Fits (T : Table) (i : ℕ) (f : ℕ → ℕ) : Prop :=
  Set.InjOn f ↑(band i) ∧ ∀ j ∈ band i, f j ∈ palette T i j

lemma prior_ne {i j k : ℕ} {T : Table} {f : ℕ → ℕ}
    (h : Fits T j f) (hij : j ∈ band i) (hj : j < i)
    (hk : k ∈ band i) (hkj : k < j) : f i ≠ T k i := by
  have h₀ := h.2 i (band_symm hij)
  rw [palette, if_neg (by omega), if_neg (by omega)] at h₀
  intro he
  apply (mem_sdiff.mp h₀).2
  exact mem_image.mpr ⟨k, mem_Ioo.mpr ⟨(mem_band.mp hk).1, hkj⟩, he.symm⟩

lemma high_capacity (T : Table) {i j : ℕ} (hj : j ∈ band i) (hij : i < j) :
    j - cut i - 1 ≤ #(palette T i j) := by
  have hi := band_source hj
  have hlo := (mem_band.mp (band_symm hj)).1
  have hhi := (mem_band.mp hj).2.1
  have hd := top_parts i
  have hdiff : j - cut j ≤ top i - i + 1 := by
    have hti := le_top i
    have hstep (m : ℕ) : top m + 1 ≤ top (m+1) := by
      have hm : top m ≤ 2*m := by
        unfold top
        have := Nat.sqrt_le' (2*m^2)
        nlinarith
      unfold top at *
      exact Nat.le_sqrt'.mpr (by nlinarith [Nat.sqrt_le' (2*m^2)])
    have hmon : Monotone (fun m : ℕ => top m - m) := monotone_nat_of_le_succ
      (fun m => by have := hstep m; omega)
    have hcut := hmon (show cut j + 1 ≤ i by omega)
    have hb : j ≤ top (cut j + 1) := (band_iff (Nat.succ_pos (cut j))).mpr (Nat.lt_succ_self (cut j))
    dsimp at hcut
    omega
  rw [palette, if_neg (by omega), if_neg (by omega)]
  let U := (Ioo (cut j) i).image (fun k => T k j)
  have h₁ := card_sdiff_add_card_inter (Ioc 0 (cut i)) U
  have h₂ : #((Ioc 0 (cut i)) ∩ U) ≤ #(Ioo (cut j) i) :=
    (card_le_card inter_subset_right).trans card_image_le
  rw [Nat.card_Ioc] at h₁
  rw [Nat.card_Ioo] at h₂
  change _ ≤ #(Ioc 0 (cut i) \ U)
  omega

lemma hall {T : Table} {i : ℕ} (h : ∀ k < i, Fits T k (T k))
    (S : Finset ℕ) (hS : S ⊆ band i) : #S ≤ #(S.biUnion (palette T i)) := by
  by_cases hx : i ∈ S
  · have hcard := card_le_card hS
    rw [band_card (band_source (hS hx))] at hcard
    have hsub := card_le_card (subset_biUnion_of_mem (palette T i) hx)
    simp [palette] at hsub
    exact hcard.trans hsub
  by_cases hy : ∃ k ∈ S, i < k
  · obtain ⟨k, hk, hk'⟩ := hy
    let j := S.max' ⟨k, hk⟩
    have hj : j ∈ S := S.max'_mem _
    have hij : i < j := hk'.trans_le (S.le_max' k hk)
    have hsub : S ⊆ (Ioc (cut i) j).erase i := by
      intro u hu
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,
        mem_Ioc.mpr ⟨(mem_band.mp (hS hu)).1, S.le_max' u hu⟩⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem (mem_Ioc.mpr ⟨cut_lt (band_source (hS hj)), hij.le⟩),
      Nat.card_Ioc] at hcard
    exact (hcard.trans (high_capacity T (hS hj) hij)).trans
      (card_le_card (subset_biUnion_of_mem (palette T i) hj))
  have hsmall (j : ℕ) (hj : j ∈ S) : j < i := by
    have := show j ≠ i from fun e => hx (e ▸ hj)
    have := show ¬ i < j from fun e => hy ⟨j, hj, e⟩
    omega
  have hinj : Set.InjOn (fun j => T j i) ↑S := by
    intro j hj k hk he
    rcases lt_trichotomy j k with hl | hl | hl
    · exact (prior_ne (h k (hsmall k hk)) (hS hk) (hsmall k hk) (hS hj) hl he.symm).elim
    · exact hl
    · exact (prior_ne (h j (hsmall j hj)) (hS hj) (hsmall j hj) (hS hk) hl he).elim
  calc
    #S = #(S.image (fun j => T j i)) := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card (by
      intro x hx'
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx'
      exact mem_biUnion.mpr ⟨j, hj, by simp [palette, hsmall j hj]⟩)

end PrefixColours
