import CircuitProof.Token

/-! Context lemma. A derivation may be run on one factor of a product
while parking the other factor at an arbitrary fixed point on the spare
side of every CS step. In vector spaces the point used is zero. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

abbrev split (D H : Datum) : Datum where
  X := D.X × H.X
  I := D.I ⊕ H.I
  W := Sum.elim D.W H.W
  r := Sum.rec (fun i x ↦ D.r i x.1) (fun i x ↦ H.r i x.2)

def along (γ : Track D E) (H : Datum) : Track (split D H) (split E H)
  | .inl j, .inl i, p => γ j i p
  | .inr j, .inr i, p => j = i ∧ p = false
  | _, _, _ => False

def pairSigma (u : Morph D E γ) (z : E.X) (t : H.X) :
    ∀ j i, (split E H).W j → (split D H).W i
  | .inl j, .inl i => u.σ j i
  | .inl _, .inr i => fun _ ↦ H.r i t
  | .inr _, .inl i => fun _ ↦ D.r i (u.θ z)
  | .inr j, .inr i => fun v ↦ if e : j = i then e ▸ (show H.W j from v) else H.r i t

def paired (u : Morph D E γ) (z : E.X) (t : H.X) :
    Morph (split D H) (split E H) (along γ H) where
  α := Sum.elim (fun i ↦ (u.α i).map Sum.inl) (fun i ↦ some (.inr i))
  θ x := (u.θ x.1,x.2)
  σ := pairSigma u z t
  hit := by
    rintro (i|i) (j|j) h x <;> simp [Sum.elim,Option.map_eq_some_iff] at h
    · exact u.hit i j h x.1
    · subst j
      simp [split,pairSigma]
  sink := by
    rintro (i|i) h x y <;> simp [Sum.elim] at h
    exact u.sink i h x.1 y.1
  respect := by
    rintro (j|j) (i|i) p h <;> simp only [along] at h
    · obtain ⟨rfl,hit,uniq,e,he⟩ := u.respect _ _ _ h
      refine ⟨rfl,by simp [hit],?_,e,he⟩
      rintro (k|k) hk <;> simp [Option.map_eq_some_iff] at hk
      exact congrArg Sum.inl (uniq _ hk)
    · obtain ⟨rfl,rfl⟩ := h
      refine ⟨rfl,rfl,?_,rfl,?_⟩
      · rintro (k|k) hk <;> simp [Option.map_eq_some_iff] at hk
        rw [hk]
      · funext x
        simp [pairSigma]

end
end CircuitProof
