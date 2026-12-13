import GuardedDuality.Tape
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity

/-! # Recovering a profile from one access structure

The tested target may be any real function on subsets. The construction
in the paper supplies the indicated tests for integral block lengths of
every quasi-uniform target; precision is bounded independently of length.
-/
namespace GuardedDuality
open SecretForcing
variable {α ι : Type*} {r : Rank α} {D : Set α}

def Query (r : Rank α) (D S x : Set α) (v : ℝ) : Prop :=
  ∃ W B Q C U k Y X, Gate r D W B Q C U ∧ Tape r D W B Q C U k Y X ∧
    x ∈ X ∧ S ⊆ W ∧ v - 1 ≤ (k:ℝ)

def Link (r : Rank α) (D x o : Set α) (e : ℝ) : Prop :=
  ∃ W B Q C U k Y X, Gate r D W B Q C U ∧ Tape r D W B Q C U k Y X ∧
    x ∈ X ∧ o ∈ X ∧ r.h W + r.h x - k ≤ e

lemma Query.lower {S x : Set α} {v : ℝ} (a : Query r D S x v) : v-1 ≤ r.c x S := by
  obtain ⟨_,_,_,_,_,_,_,_,g,t,hx,hs,h⟩ := a
  exact h.trans (t.lower g hx hs)

lemma Link.upper {x o : Set α} {e : ℝ} (a : Link r D x o e) : r.c x o ≤ e := by
  obtain ⟨_,_,_,_,_,_,_,_,g,t,hx,ho,h⟩ := a
  exact (t.link g hx ho).trans h

def slots (f : ι → α) (S : Finset ι) : Set α := f '' (S : Set ι)

lemma slots_insert [DecidableEq ι] (f : ι → α) (S : Finset ι) (i : ι) :
    slots f (insert i S) = {f i} ∪ slots f S := by ext x; simp [slots]; grind

variable {o : Set α} {f : ι → α} {h : Finset ι → ℝ} {H e : ℝ}

structure Spec [DecidableEq ι] (r : Rank α) (D o : Set α) (f : ι → α)
    (h : Finset ι → ℝ) (H e : ℝ) : Prop where
  zero : h ∅ = 0
  cost : r.h o ≤ H + e - 1
  read : ∀ (S : Finset ι) (i : ι), i ∉ S →
    Query r D (slots f S) {f i} (h (S ∪ {i}) - h S)
  whole : ∀ S, Query r D (slots f S) o (H - h S)
  link : ∀ i, Link r D {f i} o e

namespace Spec
variable [DecidableEq ι]

lemma lower (a : Spec r D o f h H e) (S : Finset ι) :
    h S - S.card ≤ r.h (slots f S) := by
  induction S using Finset.induction_on with
  | empty => simp [slots,r.empty,a.zero]
  | @insert i S hi ih =>
    have b := (a.read S i hi).lower
    rw [show S ∪ {i} = insert i S by ext; simp] at b
    rw [slots_insert,Finset.card_insert_of_notMem hi]
    unfold Rank.c at b
    push_cast
    linarith

lemma attached (a : Spec r D o f h H e) (S : Finset ι) :
    r.c (slots f S) o ≤ S.card * e := by
  induction S using Finset.induction_on with
  | empty => simp [slots]
  | @insert i S hi ih =>
    rw [slots_insert,Finset.card_insert_of_notMem hi, r.chain]
    have b := (r.anti (slots f S) (Set.subset_union_right (s := {f i}))).trans ih
    push_cast
    linarith only [b,(a.link i).upper]

theorem upper (a : Spec r D o f h H e) (S : Finset ι) :
    r.h (slots f S) ≤ h S + (S.card + 1) * e := by
  have b := (a.whole S).lower
  have j := r.swap o (slots f S) ∅
  rw [Rank.zero,Rank.zero,Set.union_empty,Set.union_empty] at j
  linarith only [b,j,a.cost,a.attached S]

theorem recover [Fintype ι] (a : Spec r D o f h H e) (he : 1 ≤ e) (S : Finset ι) :
    |r.h (slots f S) - h S| ≤ (Fintype.card ι + 1 : ℝ) * e := by
  have u : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ S
  have p := mul_le_mul_of_nonneg_right (add_le_add_left u (1 : ℝ))
    (le_trans (show (0 : ℝ) ≤ 1 by simp) he)
  have q := mul_le_mul_of_nonneg_left he
    (show (0 : ℝ) ≤ Fintype.card ι + 1 by positivity)
  rw [abs_le]
  constructor <;> linarith only [a.lower S,a.upper S,u,p,q]
end Spec
end GuardedDuality
