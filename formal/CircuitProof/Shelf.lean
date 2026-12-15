import CircuitProof.Context
import CircuitProof.Select

open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

def pivot (D H : Datum) (S : Set D.I) : Set (split D H).I :=
  {j | Sum.elim (fun i ↦ i ∈ S) (fun _ ↦ False) j}

def hook (D H : Datum) (S : Set D.I) :
    (split (join D S) H).I ↪ (join (split D H) (pivot D H S)).I where
  toFun
    | .inl j => (j.1,⟨.inl j.2.val,j.2.property⟩)
    | .inr j => (false,⟨.inr j,fun h ↦ h⟩)
  inj' := by
    rintro (⟨p,i⟩|i) (⟨q,j⟩|j) h
    · exact congrArg Sum.inl (Prod.ext (congrArg (fun z ↦ z.1) h)
        (Subtype.ext (Sum.inl.inj (congrArg (fun z ↦ z.2.val) h))))
    · have e : (Sum.inl i.val : D.I ⊕ H.I) = Sum.inr j := congrArg (fun z ↦ z.2.val) h
      contradiction
    · have e : (Sum.inr i : D.I ⊕ H.I) = Sum.inl j.val := congrArg (fun z ↦ z.2.val) h
      contradiction
    · exact congrArg Sum.inr (Sum.inr.inj (congrArg (fun z ↦ z.2.val) h))

def shelf (D : Datum) (S : Set D.I) (t : H.X) :
    (split (join D S) H).X → (join (split D H) (pivot D H S)).X :=
  fun x ↦ ⟨((x.1.val.1,x.2),(x.1.val.2,t)),by
    rintro (i|i) hi
    · exact x.1.property i hi
    · exact (show False from hi).elim⟩

lemma along_cs (D : Datum) (S : Set D.I) (z : (join D S).X) (t : H.X) :
    Proves (along (tags D S) H) := by
  let L := join (split D H) (pivot D H S)
  let R := split (join D S) H
  have ty : ∀ j, R.W j = L.W (hook D H S j) := by rintro (_|_) <;> rfl
  have hit : ∀ j x, L.r (hook D H S j) (shelf D S t x) = cast (ty j) (R.r j x) := by
    rintro (⟨p,i⟩|j) x
    · cases p <;> rfl
    · rfl
  have drop : ∀ i ∉ Set.range (hook D H S), ∀ x y,
      L.r i (shelf D S t x) = L.r i (shelf D S t y) := by
    rintro ⟨p,⟨i|i,h⟩⟩ u x y
    · exact (u ⟨.inl (p,⟨i,h⟩),rfl⟩).elim
    · cases p
      · exact (u ⟨.inr i,rfl⟩).elim
      · rfl
  have m := select (D := L) (E := R) (hook D H S) (z,t) (shelf D S t) ty hit drop
  apply ((Proves.cs (split D H) (pivot D H S)).trans (.morph m)).forget
  rintro (j|j) (i|i) p h <;> simp only [along,tags] at h
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨hook D H S (.inl j),j.1,false,⟨rfl,rfl⟩,⟨rfl,rfl⟩,(Bool.xor_false _).symm⟩
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨hook D H S (.inr j),false,false,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

lemma start (h : Proves γ) (z : E.X) : Nonempty D.X := by
  induction h with
  | morph m => exact ⟨m.θ z⟩
  | cs _ _ => exact ⟨z.val.1⟩
  | trans _ _ ih ik => exact ih (ik z).some
  | forget _ _ ih => exact ih z

theorem shelve (h : Proves γ) (z : E.X) (t : H.X) : Proves (along γ H) := by
  induction h with
  | morph m => exact .morph (paired m z t)
  | cs _ _ => exact along_cs _ _ z t
  | trans _ k ih ik =>
    apply ((ih (start k z).some).trans (ik z)).forget
    rintro (j|j) (i|i) p h <;> simp only [along] at h
    · obtain ⟨l,a,b,x,y,e⟩ := h
      exact ⟨.inl l,a,b,x,y,e⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨.inr j,false,false,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  | forget _ sub ih =>
    apply (ih z).forget
    rintro (j|j) (i|i) p w <;> simp only [along] at w
    · exact sub _ _ _ w
    · exact w

end
end CircuitProof
