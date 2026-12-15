import LerayColours.Share
import LerayColours.Marked

/-! A star of principal up-sets has a two-term regularity certificate. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

def principal (A : Finset V) : Family V := {s | A ⊆ s}

omit [DecidableEq V] in
lemma principal_upper (A : Finset V) : Upper (principal A) :=
  fun _ _ e h => Subset.trans h e

lemma principal_reg (k : Type*) [Field k] {A : Finset V} (h : #A ≤ d) :
    Regular k (principal A) d := by
  intro X
  by_cases hs : X ⊆ A
  · intro a n hn f cf df _
    refine ⟨0,fun _ he => (he rfl).elim,fun s hs' => ?_⟩
    have ht := card_le_card (Subset.trans (mem_box.mp hs'.2) hs)
    rw [df.miss (by omega)]
    simp [Arrow.δ]
  obtain ⟨x,hx,ha⟩ := not_subset.mp hs
  apply Toggle.bound ((principal_upper A).slice X) (x:=x)
  intro s
  have he : A ⊆ insert x s ↔ A ⊆ s := by
    refine ⟨fun h' y hy => (mem_insert.mp (h' hy)).resolve_left ?_,
      fun h' => h'.trans (subset_insert _ _)⟩
    rintro rfl
    contradiction
  simp [principal,he,insert_subset_iff,hx]

omit [DecidableEq V] in
lemma Upper.union (hp : Upper P) (hq : Upper Q) : Upper (P ∪ Q) :=
  fun _ _ e h => Or.imp (hp e) (hq e) h

lemma Regular.unite (hp : Upper P) (hq : Upper Q) (ha : Regular k P d)
    (hb : Regular k Q d) (hc : Regular k (Q ∩ P) (d+1)) : Regular k (P ∪ Q) d := by
  intro X
  have he : ((P ∪ Q) ∩ box X) \ (P ∩ box X) = (Q ∩ box X) \ (P ∩ box X) := by
    ext; simp; tauto
  apply Bound.glue ((hp.union hq).slice X) (remove_upper hp (P ∪ Q) X)
  · rw [he]
    apply Bound.left (hq.slice X) (remove_upper hp Q X) (hb X)
    rw [show (Q ∩ box X) \ ((Q ∩ box X) \ (P ∩ box X)) = (Q ∩ P) ∩ box X by ext; simp; tauto]
    exact hc X
  rw [Set.diff_diff_cancel_left (show P ∩ box X ⊆ (P ∪ Q) ∩ box X from
    fun _ e => ⟨.inl e.1,e.2⟩)]
  exact ha X

lemma Regular.downward (h : Lower P) (hr : Regular k Pᶜ (d+1)) : Regular k P d := by
  intro X
  apply Bound.left (Lower.box X).middle (h.initial (box X))
  · simpa using (Regular.full (V:=V) k X).mono (Nat.zero_le d)
  rw [show box X \ (P ∩ box X) = Pᶜ ∩ box X by ext; simp; tauto]
  exact hr X

lemma Regular.flip (h : Upper P) (hr : Regular k P (d+1)) : Regular k Pᶜ d := by
  apply Regular.downward (P:=Pᶜ) (fun _ _ e hn hp => hn (h e hp))
  rw [compl_compl]
  exact hr

end LerayColours
