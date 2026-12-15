import FactorialThreshold.Trace

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

def meetRank (S H : Submodule K V) (s : Finset (Submodule K V)) :=
  cod (cut S H ⊔ common (reduced S s))

lemma meet_lt (hs : cod S = 1) (hh : H ≤ S) (hr : cod H = r)
    (s : Finset (Submodule K V)) : meetRank S H s < r := by
  have h1 := cod_restrict hh
  have h2 : meetRank S H s ≤ cod (cut S H) := cod_antitone le_sup_left
  rw [hs,hr] at h1
  unfold cut at h2
  omega

lemma meet_width (hh : H ≤ S) (hr : cod H = r)
    (s : Finset (Submodule K V)) :
    width (insert H s) + meetRank S H s = width (reduced S s) + r := by
  have h1 := cod_lattice (cut S H) (common (reduced S s))
  have h2 := cod_restrict hh
  have h3 := cod_restrict (inf_le_left.trans hh : H ⊓ common s ≤ S)
  have h4 : (H ⊓ common s).comap S.subtype = cut S H ⊓ common (reduced S s) := by
    rw [cut_common]
    exact cut_inf S H _
  rw [h4] at h3
  change cod (cut S H) + cod S = cod H at h2
  rw [width,common_insert,width,meetRank]
  omega

lemma meet_original (S : Submodule K V) (H : Submodule K V) (s : Finset (Submodule K V)) :
    cod (H ⊔ common s) ≤ meetRank S H s + cod S := by
  have h1 : cut S H ⊔ common (reduced S s) ≤ cut S (H ⊔ common s) := by
    rw [cut_common]
    exact sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right)
  have h2 := cod_antitone h1
  have h3 := cut_dim S (H ⊔ common s)
  have h4 := cod_antitone (le_sup_left : S ≤ S ⊔ (H ⊔ common s))
  unfold meetRank
  omega

lemma meet_price (ha : ∀ U ∈ s, U ⊔ S = ⊤)
    (hr : cod H = r) (h : ℕ) :
    volume (reduced S s) (h+1) + r.choose (h+1) ≤
    volume (insert H s) (h+1) + (meetRank S H s).choose (h+1) := by
  let p := pull S.subtype (h+1)
  let X := strip H (h+1)
  let Y := bands s (h+1)
  have hy : Y.map p = bands (reduced S s) (h+1) := reduced_bands ha h
  have hz : (X ⊓ Y).map p ≤ strip (cut S H ⊔ common (reduced S s)) (h+1) := by
    rw [←strip_cap]
    apply le_inf
    · exact (Submodule.map_mono inf_le_left).trans (band_map S H h)
    · exact (Submodule.map_mono inf_le_right).trans (hy.le.trans (bands_le _ h))
  have h1 := Submodule.finrank_mono hz
  rw [rank_strip] at h1
  have h2 := image_cost p (X ⊓ Y)
  have h3 := image_cost p Y
  rw [hy] at h3
  have h4 := Submodule.finrank_mono
    (inf_le_inf_right p.ker (inf_le_right : X ⊓ Y ≤ Y))
  have h5 := X.finrank_sup_add_finrank_inf_eq Y
  have h6 : finrank K X = r.choose (h+1) := (rank_strip H).trans (by rw [hr])
  have h7 : bands (insert H s) (h+1) = X ⊔ Y := Finset.iSup_insert H s _
  unfold volume meetRank
  rw [h7]
  omega


end FactorialThreshold
end
