import GuardedDuality.Ordered
import GuardedDuality.Edges
import GuardedDuality.Tight

/-! # The padding construction supplies the full amplification certificate -/
namespace GuardedDuality.Channel
open scoped Classical
noncomputable section
variable {α β I Ω K : Type} {C : ℕ}

structure Priced (f : Shares α K Ω) (k : α → ℕ) (e : α → β) (g : Sheet β) : Prop where
  reads : ∀ S, Reads f S → g.v (e '' S) = 0
  hides : ∀ S, Hides f S → g.v (e '' S) = 1
  cost : ∀ i, g.k (e i) = k i

namespace Chart
open Role
variable {c : Chart α I C} [Field K] [Fintype K] [Fintype α] [Fintype I]
  [Fintype Ω] [Nonempty Ω] {f : Shares α K Ω}

def sheet (c : Chart α I C) (f : Shares α K Ω) : Sheet c.Role where
  v := fun S => (rank (c.share f)).c {dealer} (S ∪ c.aux)
  k := fun s => match s with
    | node (.inl a) => c.key a
    | _ => C

lemma prices (c : Chart α I C) (f : Shares α K Ω) : Priced f c.key c.old (c.sheet f) := by
  constructor
  · intro S h
    have a : Reads (c.share f) (c.old '' S ∪ c.aux) := read_old (by rwa [aux_old])
    exact a.zero (d := dealer) rfl
  · intro S h
    exact (private_old (c := c) h).one (d := dealer) rfl
  · intro i; rfl

lemma paid_pair (c : Chart α I C) {x y : α} (pair : Reads f {y,x}) :
    (rank (c.share f)).c {dealer} ({c.old y} ∪ {c.old x}) = 0 := by
  have a : c.old ⁻¹' ({c.old y} ∪ {c.old x}) = {y,x} := by ext; simp [old,or_comm]
  exact (read_old (c := c) (f := f) (S := {c.old y} ∪ {c.old x}) (by rwa [a])).zero
    (d := dealer) rfl

lemma static (c : Chart α I C) {x : α} (s : Hides f {x}) :
    (rank (c.share f)).c {dealer} ({c.old x} ∪ c.aux) = 1 := by
  simpa using (private_old (c := c) s).one (d := dealer) rfl

def invoice (solo : ∀ a, Hides f {a}) {x y : α} (unit : c.key y = 1)
    (pair : Reads f {y,x}) :
    Invoice (rank (c.share f)) {dealer} c.aux (c.old x) (c.old y) C (c.key x) where
  selectors := c.line
  pair := c.paid_pair pair
  privateX := c.static (solo x)
  count := (c.bills x y).card + (Finset.univ : Finset I).card
  charged := edge '' (c.bills x y : Set c.Edge) ∪ last '' (↑(Finset.univ : Finset I) : Set I)
  sub := by
    rintro i (⟨e,_,rfl⟩ | ⟨j,_,rfl⟩)
    · exact Or.inl ⟨e,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
  amount := by
    have ne : y ≠ x := by
      rintro rfl
      exact incompatible (by simpa using pair) (solo y)
    rw [Nat.cast_add,Finset.card_univ]
    exact (c.price ne unit).le
  bill := by
    let V := {c.old y} ∪ {c.old x} ∪ (c.line : Set c.Role)
    have u (i : I) : c.sel i ∈ V := Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact last_all u _ (first_all solo V u _ (fun _ => c.bill_inside)) Finset.univ

theorem amplification (solo : ∀ a, Hides f {a})
    (has : ∀ x, ∃ y, c.key y = 1 ∧ Reads f {y,x}) :
    (c.sheet f).Amplifies (rank (c.share f)) {dealer} c.aux C := by
  refine ⟨fun _ => rfl,?_⟩
  intro i
  cases i with
  | node v =>
    cases v with
    | inl x =>
      obtain ⟨y,hy,p⟩ := has x
      exact .inr ⟨c.old y, ⟨invoice solo hy p⟩⟩
    | inr t => exact .inl le_rfl
  | _ => exact .inl le_rfl

end Chart
end
end GuardedDuality.Channel
