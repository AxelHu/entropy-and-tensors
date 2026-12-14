import GuardedDuality.Pad
import GuardedDuality.Profile

/-!
# Certificates using only access facts and individual prices

A sheet specifies an access bit (0 = read, 1 = private) and a budget
per site. The price of a set on the sheet is the sum of its budgets,
not the entropy of a particular implementation.
-/
namespace GuardedDuality
open SecretForcing
open scoped Classical
noncomputable section

variable {α : Type*} {r s : Rank α} {D V P E : Set α}

def Same (r s : Rank α) (D : Set α) := ∀ X, r.c D X = s.c D X

lemma Fresh.move {n : ℕ} (a : Fresh r D V n P) (same : Same r s D) :
    Fresh s D V n P := by
  induction a with
  | start => exact .start
  | pay prev sub hide read ih =>
    exact .pay ih sub ((same _).symm.trans hide) ((same _).symm.trans read)

lemma Receipt.move {x : α} {m k : ℝ} (a : Receipt r D E x m k) (same : Same r s D) :
    Receipt s D E x m k := by
  rcases a with h | ⟨y,⟨i⟩⟩
  · exact .inl h
  · exact .inr ⟨y,⟨⟨i.selectors,(same _).symm.trans i.pair,
      (same _).symm.trans i.privateX, i.count,i.charged,i.sub,i.amount,i.bill.move same⟩⟩⟩

structure Sheet (α : Type*) where
  v : Set α → ℝ
  k : α → ℝ

namespace Sheet

variable [Fintype α] {g : Sheet α}

def price (g : Sheet α) (S : Set α) := ∑ a ∈ S.toFinset, g.k a

structure Fits (g : Sheet α) (r : Rank α) (D : Set α) : Prop where
  access : ∀ S, r.c D S = g.v S
  caps : ∀ i, r.h {i} ≤ g.k i

lemma Fits.le (f : Fits g r D) (S : Set α) : r.h S ≤ g.price S :=
  (Dual.cap r S).trans (Finset.sum_le_sum (fun x _ => f.caps x))

/-- The full scheme has rank r. These hypotheses need to be checked only
once, for the scheme exhibited, not for an arbitrary competitor. -/
structure Amplifies (g : Sheet α) (r : Rank α) (D E : Set α) (m : ℝ) : Prop where
  base : ∀ S, r.c D (S ∪ E) = g.v S
  pad : ∀ x, Receipt r D E x m (g.k x)

omit [Fintype α] in
theorem Amplifies.fits {m : ℝ} (a : Amplifies g r D E m)
    (same : Same r s D) (all : ∀ i, s.h {i} ≤ m) :
    Fits g (s.contract E) D := by
  constructor
  · intro S
    rw [Rank.contract_c,← same,a.base]
  · exact fun x => ((a.pad x).move same).bound all

structure Pair (g : Sheet α) (B Q : Set α) : Prop where
  one : g.price B ≤ 1
  two : g.price Q ≤ 1
  priv : g.v Q = 1
  read : g.v (B ∪ Q) = 0

def Copy (g : Sheet α) (B Q X : Set α) :=
  g.v (B ∪ X) = 1 ∧ g.v (X ∪ Q) = 0

structure Base (g : Sheet α) (W B Q C U : Set α) : Prop where
  first : g.Pair B Q
  second : g.Pair C U
  disjoint : g.v (B ∪ U) = 1
  covers : B ∪ C ⊆ W

variable {W B Q C U A : Set α}

lemma Pair.key (a : g.Pair B Q) (f : Fits g r D) : Key r D B Q :=
  ⟨(f.le _).trans a.one,(f.le _).trans a.two,(f.access _).trans a.priv,
    (f.access _).trans a.read⟩

lemma Base.gate (a : g.Base W B Q C U) (f : Fits g r D) :
    Gate r D W B Q C U :=
  ⟨a.first.key f,a.second.key f,(f.access _).trans a.disjoint,a.covers⟩

omit [Fintype α] in
lemma Copy.contains (a : g.Copy B Q A) (f : Fits g r D) :
    Contains r D B Q A := ⟨(f.access _).trans a.1,(f.access _).trans a.2⟩

inductive Strip (g : Sheet α) (W B Q C U : Set α) :
    ℕ → Set α → Set (Set α) → Prop
  | zero (X : Set (Set α)) : Strip g W B Q C U 0 ∅ X
  | next {n : ℕ} {X : Set (Set α)} {Z Y A : Set α}
    (prev : Strip g W B Q C U n Z (insert Y (insert A X)))
    (priceY : g.price Y ≤ (n:ℝ) + 1 + 1)
    (priceA : g.price A ≤ (n:ℝ) + 1 + 2)
    (plain : g.Copy B Q Y)
    (twist : g.Copy B Q A)
    (loc : g.Copy C U A)
    (hide : g.v (A ∪ Z ∪ W) = 1)
    (read : g.v (Y ∪ A ∪ W) = 0)
    (seen : ∀ x ∈ X, g.v (x ∪ A ∪ W) = 0)
    (free : ∀ x ∈ X, g.v (Y ∪ (Z ∪ x) ∪ W) = 1) :
    Strip g W B Q C U (n+1) Y X

lemma Strip.tape {k : ℕ} {Y : Set α} {X : Set (Set α)} (a : g.Strip W B Q C U k Y X)
    (f : Fits g r D) : Tape r D W B Q C U k Y X := by
  induction a with
  | zero => exact .zero _
  | next prev pY pA plain twist loc hide read seen free ih =>
    refine .next ih ((f.le _).trans pY) ((f.le _).trans pA)
      (plain.contains f) (twist.contains f) (loc.contains f) ?_ ?_ ?_ ?_
    · rw [Rank.contract_c,f.access,hide]
    · rw [Rank.contract_c,f.access,read]
    · intro x hx
      rw [Rank.contract_c,f.access,seen x hx]
    · intro x hx
      rw [Rank.contract_c,f.access,free x hx]

def Test (g : Sheet α) (S x : Set α) (v : ℝ) : Prop :=
  ∃ W B Q C U k Y X, g.Base W B Q C U ∧ g.Strip W B Q C U k Y X ∧
    x ∈ X ∧ S ⊆ W ∧ v - 1 ≤ (k:ℝ)

def Tag (g : Sheet α) (x o : Set α) (e : ℝ) : Prop :=
  ∃ W B Q C U k Y X, g.Base W B Q C U ∧ g.Strip W B Q C U k Y X ∧
    x ∈ X ∧ o ∈ X ∧ g.price W + g.price x - k ≤ e

lemma Test.check {S x : Set α} {v : ℝ} (a : g.Test S x v) (f : Fits g r D) :
    Query r D S x v := by
  obtain ⟨_,_,_,_,_,_,_,_,b,t,hx,hs,h⟩ := a
  exact ⟨_,_,_,_,_,_,_,_,b.gate f,t.tape f,hx,hs,h⟩

lemma Tag.check {x o : Set α} {e : ℝ} (a : g.Tag x o e) (f : Fits g r D) :
    Link r D x o e := by
  obtain ⟨W,_,_,_,_,k,_,_,b,t,hx,ho,h⟩ := a
  exact ⟨_,_,_,_,_,_,_,_,b.gate f,t.tape f,hx,ho,
    (by linarith only [h,f.le W,f.le x])⟩

variable {ι : Type*} [DecidableEq ι]

structure Plan (g : Sheet α) (o : Set α) (f : ι → α) (h : Finset ι → ℝ)
    (H e : ℝ) : Prop where
  zero : h ∅ = 0
  cost : g.price o ≤ H + e - 1
  read : ∀ (S : Finset ι) (i : ι), i ∉ S →
    g.Test (slots f S) {f i} (h (S ∪ {i}) - h S)
  whole : ∀ S, g.Test (slots f S) o (H - h S)
  tag : ∀ i, g.Tag {f i} o e

theorem Plan.spec {o : Set α} {f : ι → α} {h : Finset ι → ℝ} {H e : ℝ}
    (a : g.Plan o f h H e) (w : Fits g r D) : Spec r D o f h H e :=
  ⟨a.zero,(w.le o).trans a.cost,fun S i hi => (a.read S i hi).check w,
     fun S => (a.whole S).check w, fun i => (a.tag i).check w⟩

end Sheet
end
end GuardedDuality
