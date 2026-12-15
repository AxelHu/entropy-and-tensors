import FactorialThreshold.Pressure

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {s t : Finset (Submodule K V)} {A H T : Submodule K V}

def separated (s : Finset (Submodule K V)) : Prop :=
  ∀ H ∈ s, H ⊔ common (s.erase H) = ⊤

lemma separate_subset (hs : separated s) (ht : t ⊆ s) : separated t := by
  intro H hH
  have hc : common (s.erase H) ≤ common (t.erase H) :=
    le_iInf fun _ => le_iInf fun hi => common_le (erase_subset_erase H ht hi)
  exact top_unique ((hs H (ht hH)).ge.trans (sup_le_sup_left hc _))

lemma bands_insert (s : Finset (Submodule K V)) (H : Submodule K V) (k : ℕ) :
    bands (insert H s) k = strip H k ⊔ bands s k := Finset.iSup_insert H s _

variable [FiniteDimensional K V]

lemma separate_zero (hH : H ⊔ common s = ⊤) (k : ℕ) :
    Disjoint (strip H (k+1)) (bands s (k+1)) := by
  refine disjoint_iff_inf_le.mpr ((inf_le_inf_left _ (bands_le s k)).trans ?_)
  rw [strip_cap,hH]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hz
  have hh := height hf hz
  have hc := cod_add (⊤ : Submodule K V)
  simp at hc
  omega

lemma caps_separate (A : Submodule K V) (hH : H ⊔ common s = ⊤) (k : ℕ) :
    strip A (k+2) ⊓ bands (insert H s) (k+2) =
    strip (A ⊔ H) (k+2) ⊔ (strip A (k+2) ⊓ bands s (k+2)) := by
  rw [bands_insert, ←strip_cap A H (k+1)]
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left)
    (inf_le_inf_left _ le_sup_right))
  intro f hf
  obtain ⟨g,hg,u,hu,rfl⟩ := Submodule.mem_sup.mp hf.2
  apply Submodule.mem_sup.mpr
  have hc (x : V) (hx : x ∈ A) : g.curryLeft x = 0 ∧ u.curryLeft x = 0 := by
    have e : g.curryLeft x + u.curryLeft x = 0 :=
      LinearMap.mem_ker.mp (in_strip.mp hf.1 hx)
    have ei := eq_neg_of_add_eq_zero_left e
    have hn : g.curryLeft x ∈ strip (common s) (k+1) := by
      rw [ei]
      exact Submodule.neg_mem _ (factor (bands_le s (k+1) hu) x)
    have hn' : g.curryLeft x ∈ strip (H ⊔ common s) (k+1) := by
      rw [←strip_cap H _ k]
      exact ⟨factor hg x,hn⟩
    have h0 : g.curryLeft x = 0 := by
      by_contra h
      have hh := height hn' h
      rw [hH] at hh
      have hh' := cod_add (⊤ : Submodule K V)
      simp at hh'
      omega
    exact ⟨h0, by simpa [h0] using e⟩
  exact ⟨g,⟨in_strip.mpr fun x hx => (hc x hx).1,hg⟩,u,
    ⟨in_strip.mpr fun x hx => (hc x hx).2,hu⟩,rfl⟩

/-- The exterior intersection identity with a collection of direct pieces. -/
theorem block_intersection (A : Submodule K V) (hs : separated s) (k : ℕ) :
    finrank K ↥(strip A (k+2) ⊓ bands s (k+2)) =
        ∑ H ∈ s, (cod (A ⊔ H)).choose (k+2) := by
  induction s using Finset.induction_on with
  | empty =>
    have hx : bands (∅ : Finset (Submodule K V)) (k+2) = ⊥ :=
      bot_unique (iSup_le fun H => iSup_le fun hH => (notMem_empty H hH).elim)
    simp [hx]
  | @insert H s hH ih =>
    have he := hs H (mem_insert_self ..)
    rw [erase_insert hH] at he
    have hd := (separate_zero he (k+1)).mono
      (below (le_sup_right : H ≤ A ⊔ H) (k+1)) (inf_le_right (a := strip A (k+2)))
    have hr := (strip (A ⊔ H) (k+2)).finrank_sup_add_finrank_inf_eq
      (strip A (k+2) ⊓ bands s (k+2))
    rw [hd.eq_bot,finrank_bot,add_zero,rank_strip,
      ih (separate_subset hs (subset_insert ..))] at hr
    rw [caps_separate A he, sum_insert hH]
    exact hr


end NullWindow
end
