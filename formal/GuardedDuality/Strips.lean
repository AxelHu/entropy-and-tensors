import GuardedDuality.Followers

/-! # Every finite panel supplies the required strips -/

namespace GuardedDuality.Channel.Panel
open scoped Classical
noncomputable section
open Role
variable {M I Ω K : Type} [Field K] {a : Panel M I Ω K} {S : Set a.Role}

def Prefix {β : Type} (e : a.Role → β) (i : I) (n : ℕ) (Z : Set β) :=
  ∀ c, (∀ j, c = some j → n ≤ j.val) → Z ⊆ e '' a.safe i c

def Next {β : Type} (e : a.Role → β) (i : I) (n : ℕ) (X : Set (Set β)) :=
  ∀ q ∈ X, ∃ x, a.Follows i n x ∧ q = {e x}

lemma prefixOf {β : Type} (e : a.Role → β) (i) (j : Fin (a.len i)) :
    Prefix e i (j.val+1) {e (plain i j)} := by
  intro c l
  exact Set.singleton_subset_iff.mpr ⟨plain i j,safe_plain.mpr ⟨rfl,l⟩,rfl⟩

lemma Next.inserted {β : Type} {e : a.Role → β} {i} (j : Fin (a.len i))
    {X : Set (Set β)} (u : Next e i (j.val+1) X) :
    Next e i j.val (insert {e (plain i j)} (insert {e (twist i j)} X)) := by
  rintro _ (rfl|rfl|h)
  · exact ⟨_,.clear (j := j) le_rfl,rfl⟩
  · exact ⟨_,.masked (j := j) le_rfl,rfl⟩
  obtain ⟨x,t,rfl⟩ := u _ h
  exact ⟨x,t.earlier,rfl⟩


variable [Fintype I] {raw : M → ℕ} {aux : I → ℕ} {β : Type}
  {e : a.Role → β} {g : Sheet β} [Nonempty Ω] [Nonempty I]
  (p : Priced a.offer (a.cost raw aux) e g)
include p

lemma earlier_hidden {i} (j : Fin (a.len i)) {Z : Set β} (h : Prefix e i j.val Z) :
    g.v ({e (twist i j)} ∪ Z ∪ e '' a.window i) = 1 := by
  refine shielded p (i := i) (c := some j)
    (Set.union_subset (Set.union_subset ?_ (h _ (by simp))) (Set.image_mono (a.window_safe _ _)))
  exact Set.singleton_subset_iff.mpr ⟨twist i j,by simp,rfl⟩

lemma later_hidden {i} (j : Fin (a.len i)) {Z : Set β} (h : Prefix e i j.val Z)
    {x} (f : a.Follows i (j.val+1) x) :
    g.v ({e (plain i j)} ∪ (Z ∪ {e x}) ∪ e '' a.window i) = 1 := by
  obtain ⟨c,hc,hx⟩ := f.scope
  refine shielded p (i := i) (c := c)
    (Set.union_subset (Set.union_subset (prefixOf e i j c hc) (Set.union_subset
      (h c (fun n t => Nat.le_of_succ_le (hc n t))) ?_)) (Set.image_mono (a.window_safe _ _)))
  exact Set.singleton_subset_iff.mpr ⟨x,hx,rfl⟩

lemma strips [Fintype β] (i : I) (n : ℕ) (sub : n ≤ a.len i)
    (X : Set (Set β)) (u : Next e i n X) :
    ∃ Z, Prefix e i n Z ∧
      g.Strip (e '' a.window i) {e (axis (some i))} {e (axis none)}
        {e (Role.guard i)} {e (unlock i)} n Z X := by
  induction n generalizing X with
  | zero => exact ⟨∅,fun _ _ => Set.empty_subset _,.zero _⟩
  | succ n ih =>
    let j : Fin (a.len i) := ⟨n,sub⟩
    obtain ⟨Z,hZ,r⟩ := ih (Nat.le_of_succ_le sub) _ (Next.inserted j u)
    refine ⟨_,prefixOf e i j,.next r ?_ ?_ (clear_copy p i j) (masked_copy p i j)
      (guard_copy p i j) (earlier_hidden p j hZ) (solves p i j) ?_ ?_⟩
    · simp [cost_of p,cost,j]
    · simp [cost_of p,cost,j]
    · intro x hx
      obtain ⟨y,fy,rfl⟩ := u x hx
      simpa only [Set.image_union,Set.image_singleton] using p.reads _ (Follows.recovers j fy)
    · intro x hx
      obtain ⟨y,fy,rfl⟩ := u x hx
      exact later_hidden p j hZ fy

theorem test [Fintype β] (i : I) (m : M) (opt : m ∈ a.can i)
    {Y : Set β} (ys : Y ⊆ e '' a.window i) {v : ℝ} (h : v - 1 ≤ a.len i) :
    g.Test Y {e (data m)} v := by
  have n : Next e i (a.len i) {{e (data m)}} := by
    rintro _ rfl
    exact ⟨_,.optional opt,rfl⟩
  obtain ⟨_,_,t⟩ := strips p i _ le_rfl _ n
  exact ⟨_,_,_,_,_,_,_,_,foundation p i,t,by simp,ys,h⟩

theorem tagTest [Fintype β] (i : I) (m o : M) (x : m ∈ a.can i) (z : o ∈ a.can i)
    {δ : ℝ} (h : g.price (e '' a.window i) + g.price {e (data m)} - a.len i ≤ δ) :
    g.Tag {e (data m)} {e (data o)} δ := by
  have n : Next e i (a.len i) {{e (data m)},{e (data o)}} := by
    rintro _ (rfl|rfl)
    · exact ⟨_,.optional x,rfl⟩
    · exact ⟨_,.optional z,rfl⟩
  obtain ⟨_,_,t⟩ := strips p i _ le_rfl _ n
  exact ⟨_,_,_,_,_,_,_,_,foundation p i,t,by simp,by simp,h⟩

end
end GuardedDuality.Channel.Panel
