import GuardedDuality.Padded

/-! # Charging every edge in arbitrary order before the exposed pads -/
namespace GuardedDuality.Channel.Chart
open Role
open scoped Classical
noncomputable section
variable {α I Ω K : Type} {C : ℕ} {c : Chart α I C} [Field K] {f : Shares α K Ω}
  {S : Set c.Role}

lemma just_one {e : c.Edge} (R : Set c.Edge) (ne : e ∉ R)
    (solo : ∀ a, Hides f {a}) :
    Hides (c.share f) ({c.sel (c.source e), node e.1} ∪ edge '' R) := by
  apply hidden
  · cases h : e.1 with
    | inl x =>
      apply (solo x).less
      simp [Set.subset_def,old,sel]
    | inr x =>
      apply (hidden_empty f).less
      simp [Set.subset_def,old,sel]
  · simp [sel]
  · simp [sel]
  · intro a ha ht hs
    simp only [sel,Set.mem_union,Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_image, Role.node.injEq, Role.edge.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false,exists_false,or_false,false_or, exists_eq_right] at ha ht hs
    rcases ht with ht | ht <;> rcases hs with hs | hs
    · exact c.no_loop a (by rw [ht,hs])
    · exact c.no_return ht hs.symm
    · exact ne ((c.unique ht hs) ▸ ha)
    · exact c.no_loop a (ht.trans hs.symm)

lemma last_only {i : I} (R : Set c.Edge) (Q : Set I) (ne : i ∉ Q) :
    Hides (c.share f) ({c.sel i} ∪ (edge '' R ∪ last '' Q)) := by
  apply hidden
  · apply (hidden_empty f).less
    simp [Set.subset_def,old,sel]
  · simp [sel]
  · simp [sel]; exact fun j h => ne ∘ (fun e => e ▸ h)
  · intro a _ ht hs
    simp [sel] at ht hs
    exact c.no_loop a (by rw [ht,hs])

variable [Fintype K] [Fintype α] [Fintype I] [Fintype Ω] [Nonempty Ω]

lemma first_all (solo : ∀ a, Hides f {a}) (V : Set c.Role)
    (u : ∀ i, c.sel i ∈ V) (R : Finset c.Edge) (r : ∀ e ∈ R, node e.1 ∈ V) :
    Fresh (rank (c.share f)) {dealer} V R.card (edge '' (R : Set c.Edge)) := by
  induction R using Finset.induction_on with
  | empty => simpa using (Fresh.start (r := rank (c.share f)) (D := {dealer}) (V := V))
  | @insert e R h ih =>
    rw [Finset.card_insert_of_notMem h,Finset.coe_insert,Set.image_insert_eq]
    have b := just_one (e := e) R h solo
    refine Fresh.pay (T := {c.sel (c.source e), node e.1})
      (ih (fun a ha => r a (Finset.mem_insert_of_mem ha))) ?_ (b.one (d := dealer) rfl) ?_
    · exact Set.insert_subset (u _) (Set.singleton_subset_iff.mpr (r e (by simp)))
    · exact (read_edge (f := f) (e := e) (by simp) (by simp) (by simp)).zero (d := dealer) rfl

lemma last_all {V : Set c.Role} (u : ∀ i, c.sel i ∈ V) (R : Finset c.Edge)
    (b : Fresh (rank (c.share f)) {dealer} V R.card (edge '' (R : Set c.Edge)))
    (Q : Finset I) :
    Fresh (rank (c.share f)) {dealer} V (R.card + Q.card)
      (edge '' (R : Set c.Edge) ∪ last '' (Q : Set I)) := by
  induction Q using Finset.induction_on with
  | empty => simpa
  | @insert i Q h ih =>
    rw [Finset.card_insert_of_notMem h,Finset.coe_insert,Set.image_insert_eq,
        Set.union_insert,← Nat.add_assoc]
    refine Fresh.pay (T := {c.sel i}) ih (Set.singleton_subset_iff.mpr (u i))
      ((last_only (c := c) (f := f) (i := i) R Q h).one (d := dealer) rfl) ?_
    exact (read_last (f := f) (i := i) (by simp) (by simp)).zero (d := dealer) rfl

end
end GuardedDuality.Channel.Chart
