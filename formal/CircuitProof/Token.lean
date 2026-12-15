import MarkedComplexity.Syntax
import MarkedComplexity.Rows

/-! A partition into additive components.  On an intermediate
datum, untracked summands can be arbitrary functions.  Meeting every original
colour forces the component to be a single consistently oriented copy. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

def Rich (a : Track O D) (s : Set D.I) : Prop :=
  ∀ c, ∃ i p, a i c p ∧ i ∈ s

def Copy (a : Track O D) (s : Set D.I) (g : ∀ i, D.W i → F) : Prop :=
  ∃ (idx : O.I → D.I) (r : Bool),
    (∀ i c b, a i c b → i ∈ s → i = idx c ∧ b = r) ∧
    ∀ i, (∀ c, i ≠ idx c) → ∀ z, g i z = 0

def Witness (a : Track O D) (s : Set D.I) : Prop :=
  ∃ g : ∀ i, D.W i → F,
    (∀ x y, ∑ i, g i (D.r i x) = ∑ i, g i (D.r i y)) ∧
    (∀ i c b, a i c b → ∃ e : D.W i = F,
      ∀ z, g i z = if i ∈ s then cast e z else 0) ∧
    (Rich a s → Copy a s g)

def Good (a : Track O D) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (s : K → Set D.I),
    (∀ j c p, a j c p → ∃! k, j ∈ s k) ∧ ∀ k, Witness a (s k)

lemma Good.forget {b : Track O D} (h : Good a)
    (sub : ∀ j i p, b j i p → a j i p) : Good b := by
  obtain ⟨K,fin,S,U,w⟩ := h
  refine ⟨K,fin,S,fun i c p hj ↦ U _ _ _ (sub i c p hj),fun k ↦ ?_⟩
  let s := S k
  obtain ⟨g,eq,tr,pr⟩ := w k
  refine ⟨g,eq,fun i d q w ↦ tr i d q (sub _ _ _ w), fun hb ↦ ?_⟩
  have ha : Rich a s := by
    intro d
    obtain ⟨i,q,w,hi⟩ := hb d
    exact ⟨i,q,sub _ _ _ w,hi⟩
  obtain ⟨idx,r,w,z⟩ := pr ha
  exact ⟨idx,r,fun i d q b' ↦ w _ _ _ (sub i d q b'),z⟩

lemma splice {b : Track E H} (h : Good (comp (comp a γ) b)) :
    Good (comp a (comp γ b)) := by
  apply h.forget
  rintro k c _ ⟨i,p,_,ai,⟨j,q,r,g,bj,rfl⟩,rfl⟩
  exact ⟨j,p ^^ q,r,⟨i,p,q,ai,g,rfl⟩,bj,(Bool.xor_assoc p q r).symm⟩

lemma add_self (t : F) : t + t = 0 := by revert t; decide

end
end CircuitProof
