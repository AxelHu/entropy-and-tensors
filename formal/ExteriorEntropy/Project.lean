import ExteriorEntropy.LinkFlag

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

lemma project_one (S H : Submodule K V) (k : ℕ) :
    (strip H (k+1)).map (pull S.subtype (k+1)) = strip (cut S H) (k+1) := by
  obtain ⟨T,ht⟩ := (H ⊔ S).exists_isCompl
  have hs : H ⊔ T ⊔ S = ⊤ := by rw [sup_right_comm,ht.sup_eq_top]
  have hc : cut S (H ⊔ T) = cut S H := by
    apply le_antisymm _ (Submodule.comap_mono le_sup_left)
    intro x hx
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (show x.val ∈ H ⊔ T from hx)
    have hz' : z ∈ H ⊔ S := by
      have h1 : y ∈ H ⊔ S := (le_sup_left : H ≤ H ⊔ S) hy
      have h2 : y + z ∈ H ⊔ S := he.symm ▸ (le_sup_right : S ≤ H ⊔ S) x.property
      simpa using (H ⊔ S).sub_mem h2 h1
    have hz0 := Submodule.disjoint_def.mp ht.disjoint z hz' hz
    change x.val ∈ H
    rw [←he,hz0,add_zero]
    exact hy
  apply le_antisymm (band_map S H k)
  rw [←hc,←band_map_eq hs]
  exact Submodule.map_mono (below le_sup_left k)

lemma project_all (S : Submodule K V) (s : Finset (Submodule K V)) (k : ℕ) :
    (bands s (k+1)).map (pull S.subtype (k+1)) = bands (reduced S s) (k+1) := by
  simp only [bands,reduced,Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun H => iSup_le fun hH => ?_
    rw [project_one]
    exact le_iSup_of_le _ (le_iSup_of_le (mem_image_of_mem _ hH) le_rfl)
  refine iSup_le fun u => iSup_le fun hu => ?_
  obtain ⟨H,hH,rfl⟩ := mem_image.mp hu
  exact le_iSup_of_le H (le_iSup_of_le hH (project_one S H k).ge)

lemma bands_mono (ht : t ⊆ s) (k : ℕ) : bands t k ≤ bands s k :=
  iSup_le fun H => iSup_le fun hH => le_iSup_of_le H (le_iSup_of_le (ht hH) le_rfl)

variable [FiniteDimensional K V]

theorem project_link (he : ∀ H ∈ t, H ≤ S) (ht : t ⊆ s) (k : ℕ) :
    volume (reduced S s) (k+2) + cod S * volume (reduced S t) (k+1) ≤
      volume s (k+2) := by
  have heq := image_cost (pull S.subtype (k+2)) (bands s (k+2))
  rw [project_all] at heq
  have hk := (hidden_link he k).trans (Submodule.finrank_mono
    (inf_le_inf_right (pull S.subtype (k+2)).ker (bands_mono ht (k+2))))
  exact (Nat.add_le_add_left hk _).trans heq.le

lemma width_cut (s : Finset (Submodule K V)) (S : Submodule K V) :
    width (reduced S s) + cod (S ⊔ common s) = width s := by
  rw [width,cut_common]
  exact cut_dim S (common s)

theorem mixed_wider (s : Finset (Submodule K V)) (ht : uniform t r) (k : ℕ) :
    width (s ∪ t) * r.choose (k+1) + r * volume s (k+1) ≤
      width s * r.choose (k+1) + r * volume (s ∪ t) (k+1) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t _ ih =>
    rw [union_insert]
    have h' := ih (fun _ h => ht _ (mem_insert_of_mem h))
    have hi := increment (s ∪ t) k (ht i (mem_insert_self ..))
    omega


end ExteriorEntropy
end
