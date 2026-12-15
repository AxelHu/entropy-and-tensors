import MarkedComplexity.Sound
import CircuitProof.Token

/-! Manners' additional rule (B), still forgetting step counts and allowing
set maps in the ordinary steps. A matching is a bijection between subsets
of the two sets of slots. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

structure Links (D E : Datum) where
  L : Set D.I
  R : Set E.I
  pair : L ≃ R
  ty : ∀ i : L, D.W i.val = E.W (pair i).val

abbrev spliceData (u : Links D E) : Datum where
  X := {x : D.X × E.X // ∀ i : u.L,
    cast (u.ty i) (D.r i.val x.1) = E.r (u.pair i).val x.2}
  I := {i : D.I // i ∉ u.L} ⊕ {i : E.I // i ∉ u.R}
  W := Sum.elim (fun i ↦ D.W i.val) (fun i ↦ E.W i.val)
  r := Sum.rec (fun i x ↦ D.r i.val x.val.1) (fun i x ↦ E.r i.val x.val.2)

def Agree (u : Links D E) (a : Track O D) (b : Track O E) : Prop :=
  ∀ i : u.L, ∃ c p, a i.val c p ∧ b (u.pair i).val c p

def pasted (u : Links D E) (a : Track O D) (b : Track O E) : Track O (spliceData u)
  | .inl j, c, p => a j.val c p
  | .inr j, c, p => b j.val c (!p)

inductive Extra : ∀ {D E : Datum}, Track D E → Prop where
  | ordinary {D E : Datum} {γ : Track D E} (h : Proves γ) : Extra γ
  | trans {D E H : Datum} {γ : Track D E} {δ : Track E H}
      (g : Extra γ) (d : Extra δ) : Extra (comp γ δ)
  | forget {D E : Datum} {γ δ : Track D E} (g : Extra γ)
      (h : ∀ j i p, δ j i p → γ j i p) : Extra δ
  | eliminate {O D E : Datum} {a : Track O D} {b : Track O E}
      (u : Links D E) (ok : Agree u a b) (l : Extra a) (r : Extra b) :
      Extra (pasted u a b)

variable {u : Links D E} {b : Track O E} {n : ℕ} {A : Type} [AddCommGroup A]

lemma matches_eq {U V Z : Type} {p : Bool}
    {f : (Fin n → U) → A} {g : (Fin n → V) → A} {h : (Fin n → Z) → A}
    (a : Match p f g) (b : Match p f h) (e : V = Z) (x : Fin n → V) (y : Fin n → Z)
    (he : ∀ t, cast e (x t) = y t) : g x = h y := by
  obtain ⟨rfl,l⟩ := a
  obtain ⟨rfl,r⟩ := b
  have eq : x = y := funext he
  rw [l,r,eq]

def tied (u : Links D E) (g : Test D n A) (k : Test E n A) : Test (spliceData u) n A
  | .inl j, y => g j.val y
  | .inr j, y => -k j.val y

lemma tied_sum (ok : Agree u a b) {f : Test O n A} {g : Test D n A} {k : Test E n A}
    (l : ∀ j i p, a j i p → Match p (f i) (g j))
    (r : ∀ j i p, b j i p → Match p (f i) (k j))
    (x : Fin n → (spliceData u).X) :
    ∑ i, tied u g k i ((spliceData u).r i ∘ x) =
    (∑ i, g i (D.r i ∘ fun t ↦ (x t).val.1)) -
      ∑ i, k i (E.r i ∘ fun t ↦ (x t).val.2) := by
  let v := fun t ↦ (x t).val.1
  let w := fun t ↦ (x t).val.2
  have e : (∑ i : u.L, g i.val (D.r i.val ∘ v)) =
      ∑ i : u.R, k i.val (E.r i.val ∘ w) := by
    apply Fintype.sum_equiv u.pair
    intro i
    obtain ⟨c,p,l',r'⟩ := ok i
    exact matches_eq (l _ _ _ l') (r _ _ _ r') (u.ty i) _ _ fun t ↦ (x t).property i
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ u.L) (fun i ↦ g i (D.r i ∘ v)),
      ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ u.R) (fun i ↦ k i (E.r i ∘ w)),
      e,add_sub_add_left_eq_sub]
  change (∑ i : {i : D.I // i ∉ u.L} ⊕ {i : E.I // i ∉ u.R},
    tied u g k i ((spliceData u).r i ∘ x)) = _
  rw [Fintype.sum_sum_type,sub_eq_add_neg,← sum_neg_distrib]
  rfl

theorem extra_sound (h : Extra γ) (n : ℕ) (A : Type) [AddCommGroup A] :
    Sound γ n A := by
  induction h with
  | ordinary q => exact sound q _ _
  | trans _ _ ih ik =>
    intro f hf
    obtain ⟨g,hg,rf⟩ := ih f hf
    obtain ⟨k,hk,rg⟩ := ik g hg
    refine ⟨k,hk,?_⟩
    rintro z i _ ⟨j,p,q,hp,hq,rfl⟩
    exact match_trans (rf j i p hp) (rg z j q hq)
  | forget _ sub ih =>
    intro f hf
    obtain ⟨g,hg,rf⟩ := ih f hf
    exact ⟨g,hg,fun j i p a ↦ rf j i p (sub j i p a)⟩
  | eliminate u ok _ _ ih ik =>
    intro f hf
    obtain ⟨g,hg,l⟩ := ih f hf
    obtain ⟨k,hk,r⟩ := ik f hf
    refine ⟨tied u g k,?_,?_⟩
    · intro x y
      rw [tied_sum ok l r,tied_sum ok l r,hg _ (fun t ↦ (y t).val.1),
        hk _ (fun t ↦ (y t).val.2)]
    · rintro (j|j) c p h
      · exact l _ _ _ h
      · obtain ⟨e,w⟩ := r j.val c (!p) h
        refine ⟨e,fun y ↦ ?_⟩
        change -k j.val y = _
        rw [w]
        cases p <;> simp [sgn]

end
end CircuitProof
