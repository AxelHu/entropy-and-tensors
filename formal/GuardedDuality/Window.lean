import GuardedDuality.Private

/-! # Partners and bases for the priced certificate -/

namespace GuardedDuality.Channel.Panel
open scoped Classical
noncomputable section
open Role
variable {M I Ω K : Type} [Field K] {a : Panel M I Ω K} {S : Set a.Role}

variable [Fintype I] {raw : M → ℕ} {aux : I → ℕ} {β : Type}
  {e : a.Role → β} {g : Sheet β}

lemma partner [Nonempty I] (a : Panel M I Ω K) (raw : M → ℕ) (aux : I → ℕ)
    (outside : ∀ m, ∃ i, m ∉ a.must i ∧ m ∉ a.can i) (x : a.Role) :
    ∃ y, a.cost raw aux y = 1 ∧ Reads a.offer {y,x} := by
  have ax (i : I) (h : some i ∈ axisSet {x}) :
      ∃ y, a.cost raw aux y = 1 ∧ Reads a.offer {y,x} := by
    refine ⟨axis none,rfl,axes_read (b := some i) (c := none) ?_ (.inl (by simp))
      (Option.some_ne_none i)⟩
    simp only [axisSpec] at h ⊢
    grind
  cases x with
  | data m =>
    obtain ⟨i,w,z⟩ := outside m
    exact ⟨Role.guard i,rfl,clash (i := i) (.inr ⟨m,by simp,w,z⟩) (.inl (by simp))⟩
  | label i => exact ax i (.inr ⟨i,rfl,.inl (by simp)⟩)
  | plain i j => exact ax i (.inr ⟨i,rfl,.inr (.inl ⟨j,by simp⟩)⟩)
  | twist i j => exact ax i (.inr ⟨i,rfl,.inr (.inr ⟨j,by simp⟩)⟩)
  | guard i => exact ⟨unlock i,rfl,clash (i := i) (.inl (by simp)) (.inl (by simp))⟩
  | unlock i => exact ⟨Role.guard i,rfl,clash (i := i) (.inl (by simp)) (.inl (by simp))⟩
  | axis b =>
    cases b with
    | some i => exact ax i (.inl (by simp))
    | none =>
      obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨axis (some i),rfl,axes_read (b := some i) (c := none) (.inl (by simp))
        (.inl (by simp)) (Option.some_ne_none i)⟩

def window (a : Panel M I Ω K) (i : I) : Set a.Role :=
  {label i,axis (some i),Role.guard i} ∪ data '' (a.must i : Set M)

omit [Fintype I] in
lemma revealed_window (a : Panel M I Ω K) (i : I) {S : Set a.Role}
    (w : a.window i ⊆ S) : revealed S i :=
  ⟨w (.inl (by simp)),fun m s => w (.inr ⟨m,s,rfl⟩)⟩

omit [Fintype I] in
lemma window_safe (a : Panel M I Ω K) (i : I) (c : Option (Fin (a.len i))) :
    a.window i ⊆ a.safe i c := by
  rintro _ ((rfl|rfl|rfl)|⟨m,h,rfl⟩)
  · simp
  · simp
  · simp
  · exact safe_data.mpr (.inl h)

lemma cost_of [Fintype β] (p : Priced a.offer (a.cost raw aux) e g) (r : a.Role) :
    g.price {e r} = a.cost raw aux r := by
  simp [Sheet.price,p.cost]

variable [Nonempty Ω] [Nonempty I]

lemma single (p : Priced a.offer (a.cost raw aux) e g) (r : a.Role) :
    g.v {e r} = 1 := by simpa using p.hides _ (a.solo r)

omit [Nonempty Ω] [Nonempty I] in
lemma yes (p : Priced a.offer (a.cost raw aux) e g) {x y : a.Role}
    (h : Reads a.offer {x,y}) : g.v ({e x} ∪ {e y}) = 0 := by
  simpa only [Set.image_insert_eq,Set.image_singleton,Set.singleton_union] using p.reads _ h

lemma foundation [Fintype β] (p : Priced a.offer (a.cost raw aux) e g) (i : I) :
    g.Base (e '' a.window i) {e (axis (some i))} {e (axis none)}
      {e (Role.guard i)} {e (unlock i)} := by
  refine ⟨⟨?_,?_,single p _,yes p ?_⟩,⟨?_,?_,single p _,yes p ?_⟩,?_,?_⟩
  · simp [cost_of p,cost]
  · simp [cost_of p,cost]
  · exact axes_read (b := some i) (c := none) (.inl (by simp)) (.inl (by simp))
      (Option.some_ne_none i)
  · simp [cost_of p,cost]
  · simp [cost_of p,cost]
  · exact clash (i := i) (.inl (by simp)) (.inl (by simp))
  · simpa only [Set.image_insert_eq,Set.image_singleton,Set.singleton_union] using p.hides _ (a.spare i).hides
  · exact Set.union_subset (Set.singleton_subset_iff.mpr ⟨_,.inl (by simp),rfl⟩)
      (Set.singleton_subset_iff.mpr ⟨_,.inl (by simp),rfl⟩)

end
end GuardedDuality.Channel.Panel
