import FactorialThreshold.TicketClass

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable {u b g : ℕ} {Y : Submodule K S}

lemma fibre_reserve (hr : uniform s r) (hc : ∀ H ∈ s, H ⊔ S = ⊤)
    (ht : t ⊆ s) (hn : t.Nonempty) (he : ∀ H ∈ t, cut S H = Y)
    (hv : r.choose (h+1)+b*(r-u).choose h ≤ volume t (h+1)) :
    volume (reduced S s) (h+1)+b*(r-u).choose h ≤ volume s (h+1) := by
  let p := pull S.subtype (h+1)
  have ha : bands t (h+1) ≤ bands s (h+1) :=
    iSup_le fun H => iSup_le fun hH => le_iSup_of_le H (le_iSup_of_le (ht hH) le_rfl)
  have hb : (bands t (h+1)).map p ≤ strip Y (h+1) := by
    simp only [bands,Submodule.map_iSup]
    exact iSup_le fun H => iSup_le fun hH =>
      le_of_eq ((band_map_eq (hc H (ht hH)) h).trans (by rw [he H hH]))
  obtain ⟨A,hA⟩ := hn
  have hy := uniform_cut hr hc _ (mem_image_of_mem _ (ht hA))
  rw [he A hA] at hy
  have h1 := image_cost p (bands t (h+1))
  have h2 := image_cost p (bands s (h+1))
  have h3 := Submodule.finrank_mono (inf_le_inf_right p.ker ha)
  have h4 := Submodule.finrank_mono hb
  rw [rank_strip,hy] at h4
  have h5 : (bands s (h+1)).map p = bands (reduced S s) (h+1) := reduced_bands hc h
  rw [h5] at h2
  unfold volume at hv ⊢
  omega

lemma choose_unit (r u h : ℕ) : h*(r-u).choose (h+1) ≤ r*(r-u).choose h := by
  have he := Nat.choose_succ_right_eq (r-u) h
  nlinarith only [he,Nat.zero_le ((r-u).choose (h+1)),
    Nat.mul_le_mul_right ((r-u).choose h) (show r-u-h ≤ r by omega)]


end FactorialThreshold
end
