import GuardedDuality.AccessWord
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype

/-! # The padding graph

One vertex per old role or selector. Each directed edge ends at a
particular filler slot, and starts at a selector. An edge observed
together with its two endpoints reveals the secret. There are no
other new reading events except a selector with its own final pad.
-/
namespace GuardedDuality.Channel
open scoped Classical
noncomputable section

abbrev Vertex (α I : Type) := α ⊕ I

structure Chart (α I : Type) (C : ℕ) where
  key : α → ℕ
  pos : ∀ i, 1 ≤ key i
  cap : ∀ i, key i ≤ C
  one : 1 ≤ C
  fromAt : I → Fin (C-1) → I
  distinct : ∀ i, Function.Injective (fromAt i)
  simple : ∀ i j, fromAt i j ≠ i
  oriented : ∀ i j t, fromAt (fromAt i j) t ≠ i
  fromOld : Fin (C-1) → I
  uniq : Function.Injective fromOld

namespace Chart
variable {α I Ω K : Type} {C : ℕ} (c : Chart α I C)

def cost : Vertex α I → ℕ := Sum.elim c.key (fun _ => 1)

abbrev Edge := Σ v, Fin (C-c.cost v)

def source : c.Edge → I
  | ⟨.inl a,t⟩ => c.fromOld (Fin.castLE (Nat.sub_le_sub_left (c.pos a) C) t)
  | ⟨.inr i,t⟩ => c.fromAt i t

lemma unique {e a : c.Edge} (t : e.1 = a.1) (s : c.source e = c.source a) : e = a := by
  obtain ⟨v,j⟩ := e
  obtain ⟨w,k⟩ := a
  dsimp at t
  subst w
  cases v with
  | inl v =>
    have q := c.uniq s
    have b := congrArg Fin.val q
    exact congrArg (Sigma.mk _) (Fin.ext b)
  | inr v => exact congrArg (Sigma.mk _) (c.distinct v s)

lemma no_loop (e : c.Edge) : e.1 ≠ Sum.inr (c.source e) := by
  obtain ⟨v,j⟩ := e
  cases v with
  | inl _ => simp
  | inr i => exact fun h => c.simple i j (Sum.inr.inj h).symm

lemma no_return {e a : c.Edge} (t : a.1 = Sum.inr (c.source e)) :
    e.1 ≠ Sum.inr (c.source a) := by
  obtain ⟨v,j⟩ := e
  obtain ⟨w,k⟩ := a
  dsimp at t
  subst w
  cases v with
  | inl _ => simp
  | inr i => exact fun h => c.oriented i j k (Sum.inr.inj h).symm

inductive Role (c : Chart α I C) where
  | dealer
  | node (x : Vertex α I)
  | edge (e : c.Edge)
  | last (i : I)
  deriving Fintype

open Role

def old (a : α) : c.Role := node (.inl a)
def sel (i : I) : c.Role := node (.inr i)
def aux : Set c.Role := {i | (∃ e, i = edge e) ∨ ∃ a, i = last a}

abbrev Noise (K Ω : Type) := Ω × (I → K) × (c.Edge → K)
variable [Field K] (f : Shares α K Ω)

@[implicit_reducible] def share : Shares c.Role K (c.Noise K Ω)
  | dealer => Setoid.ker Prod.fst
  | node v =>
      (match v with
        | .inl a => Setoid.comap (fun x => (x.1,x.2.1)) (f a)
        | .inr i => Setoid.ker (fun x => x.1 + x.2.2.1 i)) ⊓
      Setoid.ker (fun x j => x.2.2.2 ⟨v,j⟩)
  | edge e => Setoid.ker (fun x => x.2.2.1 (c.source e) + x.2.2.2 e)
  | last i => Setoid.ker (fun x => x.2.2.1 i)

lemma charged [Fintype K] (price : ∀ i, Pay (Fintype.card K) (c.key i) (f i))
    (x : c.Role) : Pay (Fintype.card K) C (c.share f x) := by
  have a := c.one
  have t : 0 < Fintype.card K := Fintype.card_pos
  cases x with
  | dealer => exact (scalar _).raise t a
  | edge e => exact (scalar _).raise t a
  | last i => exact (scalar _).raise t a
  | node v =>
    cases v with
    | inr i =>
      have h := (scalar (fun x : K × c.Noise K Ω => x.1 + x.2.2.1 i)).add
        (word (fun x (j : Fin (C-1)) => x.2.2.2 ⟨.inr i,j⟩))
      rw [Nat.add_sub_of_le c.one] at h
      exact h
    | inl x =>
      have h := ((price x).pull (fun z : K × c.Noise K Ω => (z.1,z.2.1))).add
        (word (fun z (j : Fin (C-c.key x)) => z.2.2.2 ⟨.inl x,j⟩))
      rw [Nat.add_sub_of_le (c.cap x)] at h
      exact h

end Chart
end
end GuardedDuality.Channel
