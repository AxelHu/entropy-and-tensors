import ExteriorEntropy.Purchase

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

lemma hidden_mono (ha : A ≤ S) (ht : t ⊆ s) (k : ℕ) :
    hidden S t k ≤ hidden A s k := by
  apply inf_le_inf (bands_mono ht k)
  intro f hf
  have hf' : f.compLinearMap S.subtype = 0 := LinearMap.mem_ker.mp hf
  apply LinearMap.mem_ker.mpr
  ext v
  exact congrArg (fun g : Alt K S k => g (A.inclusion ha ∘ v)) hf'

lemma transverse_chain (h1 : H ⊔ S = ⊤) (h2 : H ⊓ S ⊔ T = ⊤) :
    H ⊔ (S ⊓ T) = ⊤ := by
  apply top_unique
  intro x _
  have hmem : x ∈ H ⊔ S := by rw [h1];trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hmem
  have hmem' : z ∈ (H ⊓ S) ⊔ T := by rw [h2];trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hmem'
  exact Submodule.mem_sup.mpr ⟨y+a,H.add_mem hy ha.1,b,
    ⟨by simpa using S.sub_mem hz ha.2, hb⟩,add_assoc ..⟩

variable [FiniteDimensional K V]

lemma transverse_ker (h : H ⊔ S = ⊤) (k : ℕ) :
    strip H (k+1) ⊓ (pull S.subtype (k+1)).ker = ⊥ := by
  have h1 := image_cost (pull S.subtype (k+1)) (strip H (k+1))
  have h2 := cut_dim S H
  have h3 : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
  rw [sup_comm,h,h3,add_zero] at h2
  rw [band_map_eq h,rank_strip,rank_strip,h2] at h1
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem hidden_step (ht : t ⊆ s) (ha : H ≤ common t)
    (he : ∀ J ∈ t, J ≤ A) (hx : H ⊔ S = ⊤) (k : ℕ) :
    finrank K (hidden S s (k+2)) + cod A * volume (reduced A t) (k+1) ≤
      finrank K (hidden (A ⊓ S) s (k+2)) := by
  have hd : hidden S s (k+2) ⊓ hidden A t (k+2) = ⊥ := by
    apply bot_unique
    rw [←transverse_ker hx (k+1)]
    exact le_inf (inf_le_right.trans (inf_le_left.trans ((bands_le t (k+1)).trans
      (below ha (k+1))))) (inf_le_left.trans inf_le_right)
  have h1 := (hidden S s (k+2)).finrank_sup_add_finrank_inf_eq (hidden A t (k+2))
  rw [hd,finrank_bot,add_zero] at h1
  exact (Nat.add_le_add_left (hidden_link he k) _).trans
    (h1.ge.trans (Submodule.finrank_mono (sup_le (hidden_mono inf_le_right (Subset.refl _) _)
      (hidden_mono inf_le_left ht _))))


end ExteriorEntropy
end
