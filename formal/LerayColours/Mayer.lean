import LerayColours.Sequences

/-! Relative Mayer–Vietoris for two initial subfamilies, including cardinality degree zero. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

lemma Van.remove (hQ : Middle Q) (h : Initial P Q) (hv : Van a Q n)
    (hw : ∀ m, m+1=n → Van a P m) : Van a (Q \ P) n := by
  cases n with
  | succ m => exact Van.right hQ h hv (hw m rfl)
  | zero =>
    intro f cf df zf
    have z' : Cycle a Q f := by
      intro s hs
      by_cases hp : s ∈ P
      · exact cf.free h hp
      exact zf s ⟨hs,hp⟩
    obtain ⟨g,_,eg⟩ := hv _ (cf.mono (fun _ e => e.1)) df z'
    refine ⟨0,fun _ he => (he rfl).elim,fun s hs => ?_⟩
    by_cases hf : f s = 0
    · simp [Arrow.δ,hf]
    have he := card_eq_zero.mp (df s hf)
    rw [← eg s hs.1,he]
    simp [Arrow.δ]

lemma Van.union (hR : Middle R) (hp : Initial P R) (hq : Initial Q R)
    (hv : Van a P n) (hw : Van a Q n) (hi : ∀ m, m+1=n → Van a (P ∩ Q) m) :
    Van a (P ∪ Q) n := by
  have hu : Initial (P ∪ Q) R := by
    refine ⟨Set.union_subset hp.1 hq.1,fun _ _ h hs ht => ?_⟩
    exact Or.imp (hp.2 h hs) (hq.2 h hs) ht
  apply Van.glue (hR.initial hu) ⟨Set.subset_union_left,fun _ _ h hs => hp.2 h (hu.1 hs)⟩ hv
  have he : (P ∪ Q) \ P = Q \ (P ∩ Q) := by ext; simp
  rw [he]
  exact Van.remove (hR.initial hq)
    ⟨Set.inter_subset_right,fun _ _ h hs ht => ⟨hp.2 h (hq.1 hs) ht.1,hs⟩⟩ hw hi

end LerayColours
