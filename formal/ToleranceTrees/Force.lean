import ToleranceTrees.Region

/-! Force one bag to fail. Only positive answers count towards the free face. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {P : Family V} {S L U y : Finset V}
  {t d : ℕ} {v : V}

/-- After rejecting y the continuation is called with at most the shortfall
in extra mandatory vertices. Tested but absent vertices simply shrink U. -/
lemma force (hlu : L ⊆ U)
    (h : ∀ L' U', L ⊆ L' → L' ⊆ U' → U' ⊆ U → t < #(L' \ y) →
      #L' ≤ #L + (t+1 - #(L \ y)) → Piece d (region t P L' U')) :
    Piece d (region t (insert y P) L U) := by
  generalize he : U \ L = T
  induction T using Finset.strongInductionOn generalizing L U with
  | _ T ih =>
    by_cases hy : t < #(L \ y)
    · rw [clear hy]
      exact h L U Subset.rfl hlu Subset.rfl hy (Nat.le_add_right _ _)
    by_cases hu : #(U \ y) ≤ t
    · exact dead hu
    obtain ⟨v,hv,hv'⟩ := not_subset.mp (show ¬ U \ y ⊆ L \ y from
      fun he => hu ((card_le_card he).trans (le_of_not_gt hy)))
    have hU := (mem_sdiff.mp hv).1
    have hn := (mem_sdiff.mp hv).2
    have hL : v ∉ L := fun h => hv' (mem_sdiff.mpr ⟨h,hn⟩)
    have ht : v ∈ T := he ▸ mem_sdiff.mpr ⟨hU,hL⟩
    apply branch (v:=v)
    · refine ih _ (erase_ssubset ht) (insert_subset hU hlu) ?_ ?_
      · intro L' U' hl hl' hu' hy' hb
        refine h _ _ ((subset_insert _ _).trans hl) hl' hu' hy' ?_
        have he' : insert v L \ y = insert v (L \ y) := by ext; simp; grind
        rw [card_insert_of_notMem hL,he',card_insert_of_notMem (by simp [hL])] at hb
        omega
      rw [← he]
      ext
      simp
      tauto
    refine ih _ (erase_ssubset ht) (show L ⊆ U.erase v from subset_erase.mpr ⟨hlu,hL⟩)
      ?_ ?_
    · intro L' U' hl hl' hu' hy' hb
      exact h _ _ hl hl' (hu'.trans (erase_subset _ _)) hy' hb
    rw [← he]
    ext
    simp
    tauto

end ToleranceTrees
