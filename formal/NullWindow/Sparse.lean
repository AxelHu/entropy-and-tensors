import NullWindow.Cap

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable [FiniteDimensional K V] {u b : ℕ} {A S : Submodule K V}
    {B : Submodule K S} {s t : Finset (Submodule K V)}

omit [FiniteDimensional K V] in
lemma cut_fibre (hn : t.Nonempty) (hf : ∀ H ∈ t, cut S H = B) :
    reduced S t = {B} := by
  ext Y
  rw [mem_singleton,reduced,mem_image]
  constructor
  · rintro ⟨H,hH,rfl⟩
    exact hf H hH
  · rintro rfl
    obtain ⟨H,hH⟩ := hn
    exact ⟨H,hH,hf H hH⟩

lemma fibre_kernel (hf : ∀ H ∈ t, cut S H = B)
    (hB : cod B = r) (h : ℕ) :
    volume t (h+1) ≤ r.choose (h+1) +
      finrank K ↥(bands t (h+1) ⊓ (pull S.subtype (h+1)).ker) := by
  have ht : (bands t (h+1)).map (pull S.subtype (h+1)) ≤ strip B (h+1) := by
    rw [bands,Submodule.map_iSup]
    exact iSup_le fun H => by
      rw [Submodule.map_iSup]
      exact iSup_le fun hH => (band_map S H h).trans (by rw [hf H hH])
  have hx := Submodule.finrank_mono ht
  rw [rank_strip,hB] at hx
  have hv := image_cost (pull S.subtype (h+1)) (bands t (h+1))
  unfold volume
  omega

lemma fibre_width (hn : t.Nonempty) (hf : ∀ H ∈ t, cut S H = B) (hB : cod B = r) :
    cod (S ⊔ common t) = width t - r := by
  have h := cut_dim S (common t)
  rw [←cut_common,cut_fibre hn hf,show common ({B} : Finset _) = B by simp [common],hB] at h
  unfold width
  omega

/-- The sparse alternative charges only the part of the auxiliary fibre's
kernel which can already lie above the old intersection. -/
theorem sparse_price (ha : ∀ U ∈ s, U ⊔ S = ⊤)
    (hr : cod A = r) (hAS : A ≤ S) (hu : cod S = u)
    (ht : t ⊆ s) (hn : t.Nonempty) (hf : ∀ H ∈ t, cut S H = B)
    (hB : cod B = r) (h : ℕ)
    (hvol : r.choose (h+1) + (width t-r)*(r-u).choose h ≤ volume t (h+1)) :
    volume (reduced S s) (h+1) + r.choose (h+1) + (width t-r)*(r-u).choose h ≤
      volume (insert A s) (h+1) + (meetRank S A s).choose (h+1) +
      (width t-r)*(meetRank S A s + u).choose h := by
  let p := pull S.subtype (h+1)
  let X := strip A (h+1)
  let Y := bands s (h+1)
  let T := bands t (h+1)
  have hy : Y.map p = bands (reduced S s) (h+1) := reduced_bands ha h
  have hz : (X ⊓ Y).map p ≤ strip (cut S A ⊔ common (reduced S s)) (h+1) := by
    rw [←strip_cap]
    apply le_inf
    · exact (Submodule.map_mono inf_le_left).trans (band_map S A h)
    · exact (Submodule.map_mono inf_le_right).trans (hy.le.trans (bands_le _ h))
  have h1 := Submodule.finrank_mono hz
  rw [rank_strip] at h1
  have h2 := image_cost p (X ⊓ Y)
  have h3 := image_cost p Y
  rw [hy] at h3
  have h4 := (X ⊓ Y ⊓ p.ker).finrank_sup_add_finrank_inf_eq (T ⊓ p.ker)
  have h5 := X.finrank_sup_add_finrank_inf_eq Y
  have h6 : finrank K X = r.choose (h+1) := (rank_strip A).trans (by rw [hr])
  have h7 : bands (insert A s) (h+1) = X ⊔ Y := Finset.iSup_insert A s _
  have h8 : T ≤ Y := iSup_le fun U => iSup_le fun hU =>
    le_iSup_of_le U (le_iSup_of_le (ht hU) le_rfl)
  have h9 := Submodule.finrank_mono (show X ⊓ Y ⊓ p.ker ⊔ T ⊓ p.ker ≤ Y ⊓ p.ker from
    sup_le (inf_le_inf_right _ inf_le_right) (inf_le_inf_right _ h8))
  have h10 := (Submodule.finrank_mono
    (show (X ⊓ Y ⊓ p.ker) ⊓ (T ⊓ p.ker) ≤ X ⊓ T ⊓ p.ker from
      le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right))).trans
    (cap_defect hAS ht hu (fibre_width hn hf hB) h)
  have h11 : volume t (h+1) ≤ r.choose (h+1) + finrank K ↥(T ⊓ p.ker) :=
    fibre_kernel hf hB h
  unfold meetRank at h10 ⊢
  unfold volume
  rw [h7]
  omega


end NullWindow
end
