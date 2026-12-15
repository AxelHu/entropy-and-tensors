import LerayColours.Pivot
import LerayColours.Sequences

/-! Deletion and link estimates for upward families. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

def off (x : V) (P : Family V) : Family V := {s | s.erase x ∈ P}
def on (x : V) (P : Family V) : Family V := {s | insert x s ∈ P}

variable {X : Finset V} {x : V}

lemma Upper.off (h : Upper P) (x : V) : Upper (off x P) :=
  fun _ _ e hs => h (erase_subset_erase _ e) hs

lemma Upper.on (h : Upper P) (x : V) : Upper (on x P) :=
  fun _ _ e hs => h (insert_subset_insert x e) hs

omit [DecidableEq V] in
lemma Upper.slice (h : Upper P) (X : Finset V) : Middle (P ∩ box X) :=
  h.middle.inter (Lower.box X).middle

omit [DecidableEq V] in
lemma slice_initial {s : Finset V} (hX : X ⊆ s) :
    Initial (P ∩ box X) (P ∩ box s) :=
  ⟨fun _ e => ⟨e.1,Subset.trans e.2 hX⟩,fun _ _ e u v => ⟨u.1,Subset.trans e v.2⟩⟩

lemma off_toggle (hx : x ∈ X) : Toggle (off x P ∩ box X) x := by
  intro s
  simp [off,insert_subset_iff,hx]

lemma on_toggle (hx : x ∈ X) : Toggle (on x P ∩ box X) x := by
  intro s
  simp [on,insert_subset_iff,hx]

lemma Regular.zero_at (hr : Regular k P d) (h : Upper P) (x : V) :
    Regular k (off x P) d := by
  intro X
  by_cases hx : x ∈ X
  · exact Toggle.bound ((h.off x).slice X) (off_toggle hx) _ _
  have e : off x P ∩ box X = P ∩ box X := by
    ext s
    by_cases hs : s ⊆ X
    · simp [off,erase_eq_of_notMem (mt (@hs x) hx)]
    simp [hs]
  rw [e]
  exact hr X

lemma Regular.one_at (hr : Regular k P d) (h : Upper P) (x : V) :
    Regular k (on x P) d := by
  intro X
  by_cases hx : x ∈ X
  · exact Toggle.bound ((h.on x).slice X) (on_toggle hx) _ _
  have e : (on x P ∩ box (insert x X)) \ (on x P ∩ box X) =
      (P ∩ box (insert x X)) \ (P ∩ box X) := by
    ext s
    by_cases hs : x ∈ s
    · simp [on,insert_eq_of_mem hs]
    have he : s ⊆ insert x X ↔ s ⊆ X :=
      ⟨fun ht y hy => (mem_insert.mp (ht hy)).resolve_left (by rintro rfl; contradiction),
       fun ht => ht.trans (subset_insert _ _)⟩
    simp [he]
    tauto
  apply Bound.left ((h.on x).slice _) (slice_initial (subset_insert x X))
    (Toggle.bound ((h.on x).slice _) (on_toggle (mem_insert_self x X)) _ _)
  rw [e]
  exact Bound.right (h.slice _) (slice_initial (subset_insert x X))
    ((hr _).mono (Nat.le_succ d)) (hr X)

end LerayColours
