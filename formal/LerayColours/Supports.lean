import LerayColours.Share
import LerayColours.Disjoint

/-! Disjoint supports reduce to a join. Each freezing step removes a common label. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

variable [Fintype V] {X Y Z : Finset V}

def Uses (X : Finset V) (P : Family V) :=
  ∀ s t : Finset V, (∀ x ∈ X, x ∈ s ↔ x ∈ t) → (s ∈ P ↔ t ∈ P)

section
omit [Fintype V]

lemma Uses.zero_at (h : Uses X P) (x : V) : Uses (X.erase x) (off x P) := by
  intro s t he
  apply h
  intro y hy
  by_cases hn : y = x
  · simp [hn]
  simp [hn,he y (mem_erase.mpr ⟨hn,hy⟩)]

lemma Uses.one_at (h : Uses X P) (x : V) : Uses (X.erase x) (on x P) := by
  intro s t he
  apply h
  intro y hy
  by_cases hn : y = x
  · simp [hn]
  simp [hn,he y (mem_erase.mpr ⟨hn,hy⟩)]

lemma Uses.factor (hx : Uses X P) (hy : Uses Y Q) (hd : Disjoint X Y) (Z : Finset V) :
    (P ∩ Q) ∩ box Z = joinAt Y (P ∩ box (Z \ Y)) (Q ∩ box (Z ∩ Y)) := by
  ext s
  have he := hx s (s \ Y) (fun x h => by simp [disjoint_left.mp hd h])
  have he' := hy s (s ∩ Y) (fun x h => by simp [h])
  change (s ∈ P ∧ s ∈ Q) ∧ s ⊆ Z ↔
    (s \ Y ∈ P ∧ s \ Y ⊆ Z \ Y) ∧ (s ∩ Y ∈ Q ∧ s ∩ Y ⊆ Z ∩ Y)
  rw [he,he']
  constructor
  · rintro ⟨⟨hp,hq⟩,hs⟩
    exact ⟨⟨hp,sdiff_subset_sdiff hs Subset.rfl⟩,hq,inter_subset_inter hs Subset.rfl⟩
  rintro ⟨⟨hp,hs⟩,hq,ht⟩
  refine ⟨⟨hp,hq⟩,?_⟩
  rw [← unpack (r:=s) (Y:=Y)]
  exact union_subset (hs.trans sdiff_subset) (ht.trans inter_subset_left)

end

theorem Regular.disjoint (hx : Uses X P) (hy : Uses Y Q) (hd : Disjoint X Y)
    (hp : Upper P) (hq : Upper Q) (ha : Regular k P d) (hb : Regular k Q m) :
    Regular k (P ∩ Q) (d+m) := by
  intro Z
  rw [hx.factor hy hd Z]
  exact Bound.joinAt (fun _ h => Disjoint.mono_left h.2 sdiff_disjoint)
    (fun _ h => Subset.trans h.2 inter_subset_right) (hp.slice _) (hq.slice _) (ha _) (hb _)

end LerayColours
