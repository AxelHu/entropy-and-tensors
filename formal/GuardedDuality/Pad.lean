import GuardedDuality.Dual

/-! # From one maximum to many individual prices

The fresh-helper order may depend on the participant whose contribution
is being tested. No simultaneous tightness or attainment is assumed.
-/
namespace GuardedDuality
open SecretForcing
variable {α : Type*} {r : Rank α} {D P E V : Set α} {x y : α} {k C : ℝ}

inductive Fresh (r : Rank α) (D V : Set α) : ℕ → Set α → Prop
  | start : Fresh r D V 0 ∅
  | pay {n : ℕ} {P T : Set α} {i : α}
      (prev : Fresh r D V n P) (sub : T ⊆ V)
      (hide : r.c D (T ∪ P) = 1) (read : r.c D ({i} ∪ (T ∪ P)) = 0) :
      Fresh r D V (n+1) ({i} ∪ P)

lemma Fresh.bill {n : ℕ} (q : r.c D V = 0) (a : Fresh r D V n P) :
    r.c V P + n ≤ r.h V := by
  induction a with
  | start => simp
  | pay prev sub hide read ih =>
    push_cast
    linarith only [ih,r.cut q sub hide read]

/-- V is X, a complementary Y, and the selectors. P lists precisely the
helpers used in the local test. The complement still costs one after
all helpers E are exposed. -/
structure Invoice (r : Rank α) (D E : Set α) (x y : α) (C k : ℝ) where
  selectors : Finset α
  pair : r.c D ({y} ∪ {x}) = 0
  privateX : r.c D ({x} ∪ E) = 1
  count : ℕ
  charged : Set α
  sub : charged ⊆ E
  amount : (selectors.card + 2 : ℝ) * C - count ≤ k + 1
  bill : Fresh r D ({y} ∪ {x} ∪ selectors) count charged

lemma union_cap (all : ∀ i, r.h {i} ≤ C) (A : Finset α) :
    r.h (↑A) ≤ A.card * C := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [r.empty]
  | @insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.coe_insert,
        show insert i (A : Set α) = {i} ∪ (A : Set α) by ext; simp]
    push_cast
    linarith only [all i,ih,r.subadd {i} (↑A)]

theorem Invoice.charge (a : Invoice r D E x y C k) (all : ∀ i, r.h {i} ≤ C) :
    (r.contract E).h {x} ≤ k := by
  let T := ({y} : Set α) ∪ {x}
  let V := T ∪ a.selectors
  have u : r.c D V = 0 := r.recover D Set.subset_union_left a.pair
  have v := a.bill.bill u
  have w := r.unit a.privateX (r.recover D
    (show T ⊆ {y} ∪ ({x} ∪ E) by unfold T; tauto_set) a.pair)
  have z := (r.left (show T ⊆ V from Set.subset_union_left) E).trans
    (r.anti V a.sub)
  have j : r.c T E = r.c {x} E + r.c {y} ({x} ∪ E) := by
    unfold T
    rw [Set.union_comm, r.chain]
  change r.c {x} E ≤ k
  have t : r.h T ≤ C + C := (r.subadd _ _).trans (add_le_add (all y) (all x))
  linarith only [w,z,j,t,v,r.subadd T (↑a.selectors),union_cap all a.selectors,a.amount]

def Receipt (r : Rank α) (D E : Set α) (x : α) (C k : ℝ) : Prop :=
  C ≤ k ∨ ∃ y, Nonempty (Invoice r D E x y C k)

theorem Receipt.bound (a : Receipt r D E x C k) (all : ∀ i, r.h {i} ≤ C) :
    (r.contract E).h {x} ≤ k := by
  rcases a with t | ⟨_,⟨i⟩⟩
  · exact ((r.bound _ _).trans (all x)).trans t
  · exact i.charge all

end GuardedDuality
