import LerayColours.Freeze

/-! Identifying one common coordinate, without spending any degree. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

omit [DecidableEq V] in
lemma remove_upper (h : Upper P) (Q : Family V) (X : Finset V) :
    Initial ((Q ∩ box X) \ (P ∩ box X)) (Q ∩ box X) := by
  refine ⟨fun _ hs => hs.1,?_⟩
  intro s t hst hs ht
  exact ⟨hs,fun he => ht.2 ⟨h hst he.1,ht.1.2⟩⟩

lemma Regular.share (x : V) (hp : Upper P) (hq : Upper Q)
    (h₀ : Regular k (P ∩ off x Q) d) (h₁ : Regular k (on x P ∩ Q) d) :
    Regular k (P ∩ Q) d := by
  intro X
  by_cases hx : x ∈ X
  swap
  · have he : (P ∩ Q) ∩ box X = (P ∩ off x Q) ∩ box X := by
      ext s
      by_cases hs : s ⊆ X
      · simp [off,erase_eq_of_notMem (mt (@hs x) hx)]
      simp [hs]
    rw [he]
    exact h₀ X
  let C := (P ∩ Q) ∩ box X
  let D := (P ∩ off x Q) ∩ box X
  let C' := (on x P ∩ Q) ∩ box X
  let D' := (on x P ∩ off x Q) ∩ box X
  have sd : D ⊆ C := fun s hs => ⟨⟨hs.1.1,hq (erase_subset x s) hs.1.2⟩,hs.2⟩
  have sd' : D' ⊆ C' := fun s hs => ⟨⟨hs.1.1,hq (erase_subset x s) hs.1.2⟩,hs.2⟩
  have he : C \ D = C' \ D' := by
    ext s
    by_cases hs : x ∈ s
    · simp [C,D,C',D',on,insert_eq_of_mem hs]
    simp [C,D,C',D',off,erase_eq_of_notMem hs]
    tauto
  have hD' : Bound k D' (d+1) := by
    apply Toggle.bound (((hp.on x).inter (hq.off x)).slice X) (x:=x)
    intro s
    simp [on,off,insert_subset_iff,hx]
  have hL : Bound k (C' \ D') d := by
    apply Bound.left (((hp.on x).inter hq).slice X)
      (remove_upper ((hp.on x).inter (hq.off x)) (on x P ∩ Q) X) (h₁ X)
    rwa [show C' \ (C' \ D') = D' from Set.diff_diff_cancel_left sd']
  rw [←he] at hL
  apply Bound.glue ((hp.inter hq).slice X)
    (remove_upper (hp.inter (hq.off x)) (P ∩ Q) X) hL
  change Bound k (C \ (C \ D)) d
  rw [Set.diff_diff_cancel_left sd]
  exact h₀ X

end LerayColours
