import FactorialThreshold.Pressure

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

def cut (S H : Submodule K V) := H.comap S.subtype

def reduced (S : Submodule K V) (s : Finset (Submodule K V)) :=
  s.image (cut S)

omit [FiniteDimensional K V] in
lemma cut_sub (S H : Submodule K V) :
    (cut S H).map S.subtype = S ⊓ H := Submodule.map_comap_subtype ..

omit [FiniteDimensional K V] in
lemma cut_inf (S A B : Submodule K V) :
    cut S (A ⊓ B) = cut S A ⊓ cut S B := by
  ext
  rfl

omit [FiniteDimensional K V] in
lemma cut_common (S : Submodule K V) (s : Finset (Submodule K V)) :
    common (reduced S s) = cut S (common s) := by
  have eq : cut S (common s) = ⨅ H ∈ s, cut S H := by
    simp only [common,cut,Submodule.comap_iInf]
  rw [eq]
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun hi => common_le (mem_image_of_mem _ hi)
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  obtain ⟨H,hH,rfl⟩ := mem_image.mp hu
  exact iInf_le_of_le H (iInf_le_of_le hH le_rfl)

lemma cut_dim (S H : Submodule K V) : cod (cut S H) + cod (S ⊔ H) = cod H := by
  have hs : finrank K (cut S H) = finrank K ↥(S ⊓ H) := by
    rw [← S.finrank_map_subtype_eq,cut_sub]
  have := cod_add (cut S H)
  have := cod_add (S ⊓ H)
  have := cod_add S
  have := cod_lattice S H
  omega

lemma projects (hs : cod S = 1) (ha : ¬H ≤ S) : H ⊔ S = ⊤ := by
  have h1 := cod_antitone (le_sup_right : S ≤ H ⊔ S)
  have h2 : cod (H ⊔ S) ≠ 1 := by
    intro h
    have he : S = H ⊔ S := cod_eq le_sup_right (hs.trans h.symm)
    exact ha (he ▸ le_sup_left)
  apply cod_eq le_top
  have := cod_antitone (le_top : H ⊔ S ≤ ⊤)
  omega

lemma uniform_cut (hr : uniform s r) (ha : ∀ H ∈ s, H ⊔ S = ⊤) :
    uniform (reduced S s) r := by
  intro u hu
  obtain ⟨H,hH,rfl⟩ := mem_image.mp hu
  have ht : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
  have := cut_dim S H
  rwa [sup_comm,ha H hH,ht,add_zero,hr H hH] at this

omit [FiniteDimensional K V] in
lemma band_map (S H : Submodule K V) (h : ℕ) :
    (strip H (h+1)).map (pull S.subtype (h+1)) ≤ strip (cut S H) (h+1) := by
  rintro f ⟨g,hg,rfl⟩
  apply in_strip.mpr
  intro x hx
  change (g.compLinearMap S.subtype).curryLeft x = 0
  rw [AlternatingMap.curryLeft_compLinearMap,
    LinearMap.mem_ker.mp (in_strip.mp hg hx)]
  rfl

omit [FiniteDimensional K V] in
lemma band_map_eq (ha : H ⊔ S = ⊤) (h : ℕ) :
    (strip H (h+1)).map (pull S.subtype (h+1)) = strip (cut S H) (h+1) := by
  have hq : Surjective (H.mkQ.comp S.subtype) := by
    rw [← LinearMap.range_eq_top,LinearMap.range_comp,Submodule.range_subtype,
      Submodule.map_mkQ_eq_top]
    exact ha
  rw [strip, ← LinearMap.range_comp]
  change (pull (H.mkQ.comp S.subtype) (h+1)).range = _
  ext f
  rw [pull_range _ hq,in_strip,LinearMap.ker_comp,Submodule.ker_mkQ]
  rfl

omit [FiniteDimensional K V] in
lemma reduced_bands (ha : ∀ H ∈ s, H ⊔ S = ⊤) (h : ℕ) :
    (bands s (h+1)).map (pull S.subtype (h+1)) = bands (reduced S s) (h+1) := by
  simp only [bands,reduced,Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun H => iSup_le fun hH => ?_
    rw [band_map_eq (ha H hH)]
    exact le_iSup_of_le _ (le_iSup_of_le (mem_image_of_mem _ hH) le_rfl)
  refine iSup_le fun u => iSup_le fun hu => ?_
  obtain ⟨H,hH,rfl⟩ := mem_image.mp hu
  exact le_iSup_of_le H (le_iSup_of_le hH (band_map_eq (ha H hH) h).ge)


end FactorialThreshold
end
