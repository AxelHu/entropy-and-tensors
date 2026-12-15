import CircuitProof.Pair
import CircuitProof.Sparse

/-! Realizing each part of a cut independently and assembling the result.
An untracked output may collect summands from any number of parts. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

variable {A L : Set J}

def assign (M : Set J) (f : J → C) (b : J → Bool) (D : Datum) (l : D.I → J) :
    Track (circ C) D := fun i c p ↦ l i ∈ M ∧ f (l i) = c ∧ b (l i) = p

def Bundle (B : J → X → F) (M : Set J) (f : J → C) (b : J → Bool) (A : Set J) : Prop :=
  ∃ (D : Datum) (l : D.I → J) (e : ∀ i, F = D.W i) (θ : X → D.X),
    Proves (assign M f b D l) ∧
    (∀ i x, D.r i (θ x) = cast (e i) (B (l i) x)) ∧
    (∀ i, l i ∈ A) ∧ ∀ j ∈ M, j ∈ A → ∃! i, l i = j

lemma rel_sum (h : Rel B A) (x : X) : (∑ i : A, B i.val x) = 0 := by
  refine Eq.trans (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_)
    (h x)
  · exact fun j hj ↦ if_neg (fun a ↦ hj ⟨⟨j,a⟩,rfl⟩)
  · exact fun i ↦ (if_pos i.property).symm

theorem bundle (size : 3 ≤ Fintype.card C) (h : Rel B A)
    (q : Covers M f A → Pure M f b A) : Bundle B M f b A := by
  refine ⟨circ A,Subtype.val,fun _ ↦ rfl,fun x ↦ ⟨_,rel_sum h x⟩,?_,
    fun _ _ ↦ rfl,fun i ↦ i.property,fun j _ hj ↦ ⟨⟨j,hj⟩,rfl,fun _ e ↦ Subtype.ext e⟩⟩
  by_cases cov : Covers M f A
  · obtain ⟨_,⟨inj,_⟩,r,hr⟩ := q cov
    apply (permute (b := fun i : A ↦ b i.val) inj ⟨r,fun i ↦ hr _ i.property⟩).forget
    exact fun _ _ _ h ↦ h.2
  · unfold Covers at cov
    push Not at cov
    obtain ⟨m,miss⟩ := cov
    obtain ⟨u,hu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) m
    let g (i : A) := if i.val ∈ M then f i.val else u
    have never : ¬ Function.Surjective g := by
      intro onto
      obtain ⟨i,hi⟩ := onto m
      unfold g at hi
      split at hi
      · next hm => exact miss i.val i.property hm hi
      · exact hu hi
    apply (sparse (b := fun i : A ↦ b i.val) size never).forget
    rintro i _ _ ⟨hm,rfl,rfl⟩
    exact ⟨if_pos hm,rfl⟩

omit [Fintype J] in
theorem Bundle.join (z : X) (h : Bundle B M f b A) (k : Bundle B M f b L)
    (dis : ∀ j ∈ M, j ∈ A → j ∉ L) : Bundle B M f b (A ∪ L) := by
  obtain ⟨D,l,e,u,p,a,t,r⟩ := h
  obtain ⟨E,n,g,v,q,d,w,s⟩ := k
  have ty : ∀ i, F = (split D E).W i := by
    rintro (i|i)
    · exact e i
    · exact g i
  refine ⟨split D E,Sum.elim l n,ty,fun x ↦ (u x,v x),?_,?_,?_,?_⟩
  · apply (paired_proof p q (u z) (v z)).forget
    rintro (_|_) _ _ H <;> exact H
  · rintro (i|i) x
    · exact a i x
    · exact d i x
  · rintro (i|i)
    · exact Or.inl (t i)
    · exact Or.inr (w i)
  · rintro j hj (ha|hl)
    · obtain ⟨i,hi,un⟩ := r j hj ha
      refine ⟨.inl i,hi,?_⟩
      rintro (i'|i') h'
      · exact congrArg Sum.inl (un i' h')
      · exact (dis _ hj ha ((show n i' = j from h') ▸ w i')).elim
    · obtain ⟨i,hi,un⟩ := s j hj hl
      refine ⟨.inr i,hi,?_⟩
      rintro (i'|i') h'
      · exact (dis _ hj ((show l i' = j from h') ▸ t i') hl).elim
      · exact congrArg Sum.inr (un i' h')

theorem Bundle.close (h : Bundle B M f b A) (all : M ⊆ A) : Proves (ask B M f b) := by
  obtain ⟨D,l,e,u,p,a,_,r⟩ := h
  let g : Track D (binary B) := fun j i b ↦ l i = j ∧ j ∈ M ∧ b = false
  have hm : Morph D (binary B) g := by
    refine ⟨fun i ↦ some (l i),u,fun _ i ↦ cast (e i),?_,?_,?_⟩
    · intro i j eq
      obtain rfl := Option.some.inj eq
      exact a i
    · intro _ hk
      contradiction
    · rintro j i _ ⟨rfl,hj,rfl⟩
      exact ⟨rfl,rfl,fun k eq ↦ (r _ hj (all hj)).unique (Option.some.inj eq) rfl,e i,rfl⟩
  apply (p.trans (.morph hm)).forget
  rintro j c y req
  obtain ⟨i,hi,_⟩ := r j req.1 (all req.1)
  subst j
  exact ⟨i,y,false,req,⟨rfl,req.1,rfl⟩,(Bool.xor_false y).symm⟩

end
end CircuitProof
