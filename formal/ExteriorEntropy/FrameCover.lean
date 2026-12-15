import ExteriorEntropy.Frames

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V]

/-- Split all of the exterior span into the direct pieces and at most
rD−wC exceptional sites, with no dependence on ambient dimension. -/
theorem frame_cover (hr : uniform s r) (k : ℕ) :
    ∃ l ⊆ s, ∃ t ⊆ s, width l = l.card * r ∧
      t.card ≤ pressure s r (k+2) ∧
      bands s (k+2) ≤ bands l (k+2) ⊔ bands t (k+2) := by
  induction s using Finset.induction_on with
  | empty =>
    have htop : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
    exact ⟨∅,Subset.refl _,∅,Subset.refl _,by simp [width,common,htop],by simp,le_sup_left⟩
  | @insert H s hH ih =>
    have hs : uniform s r := fun _ h => hr _ (mem_insert_of_mem h)
    have h := hr H (mem_insert_self ..)
    obtain ⟨l,hl,t,ht,hw,hc,hb⟩ := ih hs
    have hl' := hl.trans (subset_insert H s)
    have ht' := ht.trans (subset_insert H s)
    have hp := pressure_mono (subset_insert H s) hr (k+1)
    by_cases hex : cod (H ⊔ common s) = 0
    · refine ⟨insert H l,insert_subset_insert H hl,t,ht',?_,hc.trans hp,?_⟩
      · have hsub : common s ≤ common l := le_iInf fun _ => le_iInf fun hH => common_le (hl hH)
        have hle := cod_antitone (sup_le_sup_left hsub H)
        have hm := cod_lattice H (common l)
        rw [width,common_insert,card_insert_of_notMem (show H ∉ l from fun h => hH (hl h)),
          Nat.succ_mul]
        unfold width at hw
        omega
      · rw [bands_insert,bands_insert,sup_assoc]
        exact sup_le_sup_left hb _
    by_cases hv : volume s (k+2) < volume (insert H s) (k+2)
    · refine ⟨l,hl',insert H t,insert_subset_insert H ht,hw,?_,?_⟩
      · have hpay := bill_if_mixed hs h (Nat.pos_of_ne_zero hex) hv
        exact (card_insert_le ..).trans ((Nat.add_le_add_right hc _).trans hpay)
      rw [bands_insert,bands_insert,sup_left_comm (bands l _)]
      exact sup_le_sup_left hb _
    have hle := bands_mono (subset_insert H s) (k+2)
    have hfin := Submodule.finrank_mono hle
    have he := Submodule.eq_of_le_of_finrank_eq hle (le_antisymm hfin (not_lt.mp hv))
    exact ⟨l,hl',t,ht',hw,hc.trans hp,he.ge.trans hb⟩

omit [FiniteDimensional K V] in
lemma bands_join (s t : Finset (Submodule K V)) (k : ℕ) :
    bands (s ∪ t) k = bands s k ⊔ bands t k := by
  apply le_antisymm _ (sup_le (bands_mono subset_union_left _) (bands_mono subset_union_right _))
  refine iSup_le fun H => iSup_le fun hH => ?_
  rcases mem_union.mp hH with h|h
  · exact le_sup_of_le_left (le_iSup_of_le H (le_iSup_of_le h le_rfl))
  · exact le_sup_of_le_right (le_iSup_of_le H (le_iSup_of_le h le_rfl))


end ExteriorEntropy
end
