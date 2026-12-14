import SecretForcing.Tower
import SecretForcing.Telescope

/-!
# Readout under exact access equations

This file needs no probability or latent source. An ordinary prefix and a
twist contain one and two guards, respectively. The access equations force
these guards to be copies in *every* polymatroid at the prescribed costs.
After conditioning on the common base, every level has one new unit.
-/
namespace GuardedDuality
open SecretForcing
variable {α : Type*} {r : Rank α} {D W B Q C U Y A : Set α}

/-- A pair of complementary unit-cost participants. -/
structure Key (r : Rank α) (D B Q : Set α) : Prop where
  one : r.h B ≤ 1
  two : r.h Q ≤ 1
  priv : r.c D Q = 1
  pair : r.c D (B ∪ Q) = 0

/-- Access data certifying that X already has the guard B. -/
def Contains (r : Rank α) (D B Q X : Set α) : Prop :=
  r.c D (B ∪ X) = 1 ∧ r.c D (X ∪ Q) = 0

lemma Key.full (b : Key r D B Q) : r.h B = 1 :=
  le_antisymm b.one ((r.unit b.priv b.pair).trans (r.bound _ _))

lemma Key.copy (b : Key r D B Q) (inc : Contains r D B Q Y) : r.c B Y = 0 := by
  have e := r.step (Z := ∅) (X := Y) (u := 0) (v := 0) (w := 0)
    (by simpa using b.priv) b.pair inc.2 (by simpa using inc.1)
    (by simpa using b.one) (by simpa using b.two) (by simp)
  exact le_antisymm (by simpa using e) (r.nn _ _)

/-- W is the conditioning coalition, including the two guards. -/
structure Gate (r : Rank α) (D W B Q C U : Set α) : Prop where
  global : Key r D B Q
  localKey : Key r D C U
  disjoint : r.c D (B ∪ U) = 1
  covers : B ∪ C ⊆ W

lemma Gate.double (g : Gate r D W B Q C U) : 2 ≤ r.h (B ∪ C) := by
  have h := r.unit g.disjoint (r.recover D
    (show C ∪ U ⊆ C ∪ (B ∪ U) by tauto_set) g.localKey.pair)
  have j := h.trans (r.anti C (show B ⊆ B ∪ U by tauto_set))
  unfold Rank.c at j
  rw [Set.union_comm] at j
  linarith only [j,g.global.full]

lemma Gate.plain (g : Gate r D W B Q C U) {k : ℝ}
    (price : r.h Y ≤ k + 1) (inc : Contains r D B Q Y) :
    (r.contract W).h Y ≤ k := by
  have j := g.global.copy inc
  change r.c Y W ≤ k
  have e := r.anti Y (show B ⊆ W from Set.Subset.trans Set.subset_union_left g.covers)
  unfold Rank.c at j e ⊢
  rw [Set.union_comm B Y] at j
  linarith only [g.global.full,j,e,price]

lemma Gate.twist (g : Gate r D W B Q C U) {k : ℝ}
    (price : r.h A ≤ k + 2) (inc : Contains r D B Q A) (loc : Contains r D C U A) :
    (r.contract W).h A ≤ k := by
  have j : r.c (B ∪ C) A = 0 := by
    rw [r.chain,g.global.copy inc,r.recover C Set.subset_union_right (g.localKey.copy loc)]
    simp
  change r.c A W ≤ k
  have e := r.anti A g.covers
  unfold Rank.c at j e ⊢
  rw [Set.union_comm (B ∪ C) A] at j
  linarith only [g.double,j,e,price]

/-- X consists of every optional reader and, recursively, every longer
prefix and twist. The local tests in 'next' use only public access facts. -/
inductive Tape (r : Rank α) (D W B Q C U : Set α) :
    ℕ → Set α → Set (Set α) → Prop
  | zero (X : Set (Set α)) : Tape r D W B Q C U 0 ∅ X
  | next {n : ℕ} {X : Set (Set α)} {Z Y A : Set α}
    (prev : Tape r D W B Q C U n Z (insert Y (insert A X)))
    (costY : r.h Y ≤ (n:ℝ) + 1 + 1)
    (costA : r.h A ≤ (n:ℝ) + 1 + 2)
    (plain : Contains r D B Q Y)
    (twist : Contains r D B Q A)
    (loc : Contains r D C U A)
    (hide : (r.contract W).c D (A ∪ Z) = 1)
    (read : (r.contract W).c D (Y ∪ A) = 0)
    (seen : ∀ x ∈ X, (r.contract W).c D (x ∪ A) = 0)
    (free : ∀ x ∈ X, (r.contract W).c D (Y ∪ (Z ∪ x)) = 1) :
    Tape r D W B Q C U (n+1) Y X

variable {k : ℕ} {X : Set (Set α)}

theorem Tape.force (g : Gate r D W B Q C U) (t : Tape r D W B Q C U k Y X) :
    (r.contract W).h Y = k ∧ ∀ x ∈ X, (r.contract W).c Y x = 0 := by
  induction t with
  | zero => simp [(r.contract W).empty]
  | @next n X Z Y A prev costY costA plain twist loc hide read seen free ih =>
    have cy := g.plain costY plain
    have ca := g.twist costA twist loc
    have dy := ih.2 Y (by simp)
    have da := ih.2 A (by simp)
    constructor
    · rw [Nat.cast_add,Nat.cast_one]
      exact (r.contract W).sharp hide read cy ih.1 dy
    intro x hx
    have dz := ih.2 x (by simp [hx])
    have ey := (r.contract W).cap (δ := 0) (e := 0)
      (by simpa using cy) ih.1.ge dy.le
    have ea := (r.contract W).cap (δ := 0) (e := 0)
      (by simpa using ca) ih.1.ge da.le
    have u := (r.contract W).step (u := 0) (v := 0) (w := 0)
      hide read (seen x hx) (free x hx) (by simpa using ey) (by simpa using ea) dz.le
    exact le_antisymm (by simpa using u) ((r.contract W).nn _ _)

theorem Tape.lower (g : Gate r D W B Q C U) (t : Tape r D W B Q C U k Y X)
    {x S : Set α} (hx : x ∈ X) (hs : S ⊆ W) : (k:ℝ) ≤ r.c x S := by
  obtain ⟨h,j⟩ := t.force g
  have a := ((r.contract W).triangle x Y ∅)
  rw [Rank.zero,Rank.zero,h,j x hx,add_zero] at a
  exact a.trans (r.anti _ hs)

theorem Tape.link (g : Gate r D W B Q C U) (t : Tape r D W B Q C U k Y X)
    {x o : Set α} (hx : x ∈ X) (ho : o ∈ X) :
    r.c x o ≤ r.h W + r.h x - k := by
  obtain ⟨h,j⟩ := t.force g
  have e := j o ho
  have a := j x hx
  rw [Rank.contract_c] at e a
  change r.c Y W = k at h
  have b := r.anti x (show Y ∪ W ⊆ Y ∪ (o ∪ W) by tauto_set)
  have u := r.bound W o
  have v := r.bound x W
  linarith only [r.swap Y x W,h,a,e,b,u,v,r.add_cost W x o,
    r.add_cost Y x (o ∪ W),show r.c x (o ∪ W) = r.c x (W ∪ o) by rw [Set.union_comm]]

end GuardedDuality
