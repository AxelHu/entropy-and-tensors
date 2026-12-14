import WireMoments.Patch

/-! Construct a permutation with prescribed short cycles and
a prescribed initial path on its one remaining cycle. -/
namespace WireMoments
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

theorem supply (L : Fin m → List I) (M : List I)
    (d : ∀ i, (L i).Nodup) (ok : ∀ i, L i ≠ []) (ms : M.Nodup) (mo : M ≠ [])
    (unique : ∀ i j x, x∈L i → x∈L j → i=j)
    (sep : ∀ i x, x∈L i → x∉M) :
    ∃ (P : Equiv.Perm I) (b : Fin (m+1) → I),
       Hits P b ∧ Runs P M ∧ ∀ i, Agrees P (L i) := by
  classical
  let U := (Finset.univ.filter (fun x : I => x∉M ∧ ∀ i, x∉L i)).toList
  have mem (x : I) : x∈U ↔ x∉M ∧ ∀ i, x∉L i := by simp [U]
  let F := M++U
  have seen (x : I) (hx : x∈F) (i : Fin m) : x∉L i := by
    rcases List.mem_append.mp hx with e|e
    · exact fun z => sep i x z e
    · exact ((mem x).mp e).2 i
  have fs : F.Nodup := by
    refine List.nodup_append.mpr ⟨ms,Finset.nodup_toList _,?_⟩
    rintro x hx y hy rfl
    exact ((mem x).mp hy).1 hx
  let G : Fin (m+1) → List I := Fin.cases F L
  have d' (i) : (G i).Nodup := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fs
    · exact d j
  have ok' (i) : G i≠[] := by
    refine Fin.cases ?_ (fun j => ?_) i
    · show M++U≠[]
      simp [mo]
    · exact ok j
  have all (x : I) : ∃ i, x∈G i := by
    by_cases h : ∃ i, x∈L i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i.succ,hi⟩
    · use 0
      show x∈M++U
      by_cases hx : x∈M
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ ((mem _).mpr ⟨hx,not_exists.mp h⟩)
  have uniq (i j) (x : I) (hi : x∈G i) (hj : x∈G j) : i=j := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · exact (seen x hi _ hj).elim
    · exact (seen x hj _ hi).elim
    · exact congrArg Fin.succ (unique _ _ x hi hj)
  obtain ⟨P,b,hp,h⟩ := pack G d' ok' all uniq
  refine ⟨P,b,hp,?_,fun i => h i.succ⟩
  intro i hi
  have e : Agrees P (M++U) := h 0
  have z := List.formPerm_apply_lt_getElem (M++U) fs i (by simp; omega)
  rw [e _ (List.mem_append_left _ (List.getElem_mem _))]
  simpa only [List.getElem_append_left (by omega : i<M.length),
    List.getElem_append_left hi] using z

omit [Fintype I] in
theorem pair_of {P : Equiv.Perm I} {x y : I} (h : Agrees P [x,y]) : Pair P x y := by
  constructor <;> rw [h _ (by simp)] <;> simp

omit [Fintype I] in
theorem triple_of {P : Equiv.Perm I} {x y z : I}
    (d : [x,y,z].Nodup) (h : Agrees P [x,y,z]) : Triple P x y z := by
  refine ⟨?_,?_,?_⟩ <;> rw [h _ (by simp)]
  · exact List.formPerm_apply_lt_getElem [x,y,z] d 0 (by simp)
  · exact List.formPerm_apply_lt_getElem [x,y,z] d 1 (by simp)
  · exact List.formPerm_cons_concat_apply_last x z [y]

end WireMoments
