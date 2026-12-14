import GuardedDuality.Window

/-! # Which reports can follow a digit? -/

namespace GuardedDuality.Channel.Panel
open scoped Classical
noncomputable section
open Role
variable {M I Ω K : Type} [Field K] {a : Panel M I Ω K} {S : Set a.Role}

inductive Follows (a : Panel M I Ω K) (i : I) (n : ℕ) : a.Role → Prop
  | optional {m : M} (h : m ∈ a.can i) : Follows a i n (data m)
  | clear {j : Fin (a.len i)} (h : n ≤ j.val) : Follows a i n (plain i j)
  | masked {j : Fin (a.len i)} (h : n ≤ j.val) : Follows a i n (twist i j)

lemma Follows.earlier {i n x} (h : a.Follows i (n+1) x) : a.Follows i n x := by
  cases h with
  | optional h => exact .optional h
  | clear h => exact .clear (le_trans (Nat.le_succ _) h)
  | masked h => exact .masked (le_trans (Nat.le_succ _) h)

lemma Follows.scope {i n x} (h : a.Follows i n x) :
    ∃ c, (∀ j, c = some j → n ≤ j.val) ∧ x ∈ a.safe i c := by
  cases h with
  | optional h => exact ⟨none,by simp,safe_data.mpr (.inr ⟨rfl,h⟩)⟩
  | clear _ => exact ⟨none,by simp,by simp⟩
  | @masked j h => exact ⟨some j,by simpa,by simp⟩

lemma Follows.recovers {i x} (j : Fin (a.len i)) (h : a.Follows i (j.val+1) x) :
    Reads a.offer ({x} ∪ {twist i j} ∪ a.window i) := by
  have v := a.revealed_window i (Set.subset_union_right (s := {x} ∪ {twist i j}))
  have t : j.val ∈ twisted ({x} ∪ {twist i j} ∪ a.window i) i := ⟨j,by simp,rfl⟩
  cases h with
  | optional h => exact solved v t h (by simp)
  | @clear l h => exact uncovered v t (.inl ⟨l,by simp,Nat.le_of_succ_le h⟩)
  | @masked l h => exact uncovered v t (.inr ⟨l,by simp,h⟩)


variable [Fintype I] {raw : M → ℕ} {aux : I → ℕ} {β : Type}
  {e : a.Role → β} {g : Sheet β} [Nonempty Ω] [Nonempty I]
  (p : Priced a.offer (a.cost raw aux) e g)
include p

lemma shielded {T : Set β} {i} {c : Option (Fin (a.len i))}
    (s : T ⊆ e '' a.safe i c) : g.v T = 1 := by
  let R := a.safe i c ∩ e ⁻¹' T
  have eq : e '' R = T := by
    ext x
    constructor
    · rintro ⟨y,⟨_,h⟩,rfl⟩
      exact h
    intro h
    obtain ⟨y,u,rfl⟩ := s h
    exact ⟨y,⟨u,h⟩,rfl⟩
  rw [← eq]
  exact p.hides R ((a.safe_quiet i c).hides.less Set.inter_subset_left)

lemma clear_copy (i) (j : Fin (a.len i)) :
    g.Copy {e (axis (some i))} {e (axis none)} {e (plain i j)} := by
  constructor
  · exact shielded p (i := i) (c := none) (Set.union_subset
      (Set.singleton_subset_iff.mpr ⟨_,by simp,rfl⟩)
      (Set.singleton_subset_iff.mpr ⟨_,by simp,rfl⟩))
  · exact yes p (axes_read (b := some i) (c := none)
      (.inr ⟨i,rfl,.inr (.inl ⟨j,by simp⟩)⟩) (.inl (by simp)) (Option.some_ne_none i))

lemma masked_copy (i) (j : Fin (a.len i)) :
    g.Copy {e (axis (some i))} {e (axis none)} {e (twist i j)} := by
  constructor
  · exact shielded p (i := i) (c := some j) (Set.union_subset
      (Set.singleton_subset_iff.mpr ⟨_,by simp,rfl⟩)
      (Set.singleton_subset_iff.mpr ⟨_,by simp,rfl⟩))
  · exact yes p (axes_read (b := some i) (c := none)
      (.inr ⟨i,rfl,.inr (.inr ⟨j,by simp⟩)⟩) (.inl (by simp)) (Option.some_ne_none i))

lemma guard_copy (i) (j : Fin (a.len i)) :
    g.Copy {e (Role.guard i)} {e (unlock i)} {e (twist i j)} := by
  constructor
  · exact shielded p (i := i) (c := some j) (Set.union_subset
      (Set.singleton_subset_iff.mpr ⟨_,by simp,rfl⟩)
      (Set.singleton_subset_iff.mpr ⟨_,by simp,rfl⟩))
  · exact yes p (clash (i := i) (.inl (by simp)) (.inr ⟨j,by simp⟩))

omit [Nonempty Ω] [Nonempty I] in
lemma solves (i) (j : Fin (a.len i)) :
    g.v ({e (plain i j)} ∪ {e (twist i j)} ∪ e '' a.window i) = 0 := by
  have h : Reads a.offer ({plain i j} ∪ {twist i j} ∪ a.window i) :=
    uncovered (a.revealed_window i Set.subset_union_right) (n := j.val)
      ⟨j,by simp,rfl⟩ (.inl ⟨j,by simp,le_rfl⟩)
  simpa only [Set.image_union,Set.image_singleton] using p.reads _ h

end
end GuardedDuality.Channel.Panel
