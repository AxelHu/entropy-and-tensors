import FactorialThreshold.Joint

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

lemma different (hne : A ≠ B) (ha : cod A = r) (hb : cod B = r) :
    cod (A ⊔ B) < r := by
  apply lt_of_le_of_ne ((cod_antitone le_sup_left).trans ha.le)
  intro he
  exact hne ((cod_eq le_sup_left (ha.trans he.symm)).trans
    (cod_eq le_sup_right (hb.trans he.symm)).symm)

lemma collision (hs : cod S = 1) (hr : uniform s r) (ha : ∀ U ∈ s, ¬U ≤ S)
    (hinj : ¬Set.InjOn (cut S) ↑s) (h : ℕ) :
    volume (reduced S s) (h+1) + (r-1).choose h ≤ volume s (h+1) := by
  have hex : ∃ A ∈ s, ∃ B ∈ s, cut S A = cut S B ∧ A ≠ B := by
    by_contra! hn
    exact hinj fun a ha b hb e => hn a ha b hb e
  obtain ⟨U,hU,V',hV,he,hne⟩ := hex
  have hu := hr U hU
  have hv := hr V' hV
  have hd := different hne hu hv
  let p := pull S.subtype (h+1)
  let X := strip U (h+1) ⊔ strip V' (h+1)
  let Y := bands s (h+1)
  have hx : X ≤ Y := by
    refine sup_le ?_ ?_
    · exact le_iSup_of_le U (le_iSup_of_le hU le_rfl)
    · exact le_iSup_of_le V' (le_iSup_of_le hV le_rfl)
  have hα : X.map p = strip (cut S V') (h+1) := by
    unfold X p
    rw [Submodule.map_sup,band_map_eq (projects hs (ha U hU)),band_map_eq (projects hs (ha V' hV)),he,sup_idem]
  have hβ : Y.map p = bands (reduced S s) (h+1) := reduced_bands (fun A a => projects hs (ha A a)) h
  have h1 := image_cost p X
  have h2 := image_cost p Y
  have h3 := Submodule.finrank_mono (inf_le_inf_right p.ker hx)
  have h4 := (strip U (h+1)).finrank_sup_add_finrank_inf_eq (strip V' (h+1))
  rw [strip_cap,rank_strip,rank_strip,rank_strip,hu,hv] at h4
  have h5 := uniform_cut hr (fun A a => projects hs (ha A a)) _ (mem_image_of_mem _ hV)
  rw [hα,rank_strip,h5] at h1
  rw [hβ] at h2
  have h6 := Nat.choose_le_choose (h+1) (show cod (U ⊔ V') ≤ r-1 by omega)
  have h7 : r.choose (h+1) = (r-1).choose h + (r-1).choose (h+1) := by
    have : r = (r-1).succ := by omega
    exact this ▸ Nat.choose_succ_succ (r-1) h
  change finrank K X + _ = _ at h4
  change _ + _ ≤ finrank K Y
  unfold volume
  omega

lemma short_collision (hs : cod S = 1) (hr : uniform s r) (ha : ∀ U ∈ s, ¬U ≤ S)
    (hH : cod H = r) (hinj : ¬Set.InjOn (cut S) ↑s) (hd : meetRank S H s < h) :
    volume (reduced S s) (h+1) + r.choose (h+1) + (r-1).choose h ≤
      volume (insert H s) (h+1) := by
  have h1 := price s H h
  have h2 := meet_original S H s
  have h3 := collision hs hr ha hinj h
  rw [hH,Nat.choose_eq_zero_of_lt (show cod (H ⊔ common s) < h+1 by omega)] at h1
  omega


end FactorialThreshold
end
