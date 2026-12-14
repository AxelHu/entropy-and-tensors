import BlockDescent.Operator

/-! Concatenation of rectangular arrays and reversal of orientation. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
  {p q n r m : ℕ}

abbrev Board (H : Type*) (p q n : ℕ) := Fin (q*n) → Fin (p*n) → H

def splitIndex (p n r : ℕ) : Fin (p*(n+r)) ≃ Fin (p*n) ⊕ Fin (p*r) :=
  Fintype.equivOfCardEq (by simp [mul_add])

def diag (w : Board H p q n) (v : Board H p q r) :
    Fin (q*n) ⊕ Fin (q*r) → Fin (p*n) ⊕ Fin (p*r) → H
  | .inl j, .inl i => w j i
  | .inr j, .inr i => v j i
  | _, _ => 0

def pile (w : Board H p q n) (v : Board H p q r) : Board H p q (n+r) :=
  fun j i => diag w v (splitIndex q n r j) (splitIndex p n r i)

lemma flip_pile (w : Board H p q n) (v : Board H p q r) :
    flip (pile w v) = pile (p:=q) (q:=p) (flip w) (flip v) := by
  ext i j
  unfold flip pile
  cases splitIndex p n r i <;> cases splitIndex q n r j <;> rfl

lemma Solves.pile {F : Probe H A C} {w : Board H p q n} {v : Board H p q r}
    (hw : Solves F w) (hv : Solves F v) : Solves F (BlockDescent.pile w v) := by
  suffices Solves F (diag w v) from this.change (splitIndex p n r) (splitIndex q n r)
  rw [solves_iff] at hw hv ⊢
  intro x hx
  rintro (i|i)
  · refine hw (fun t => x (.inl t)) (fun j => ?_) i
    simpa [Fintype.sum_sum_type,diag] using hx (.inl j)
  · refine hv (fun t => x (.inr t)) (fun j => ?_) i
    simpa [Fintype.sum_sum_type,diag] using hx (.inr j)

end
end BlockDescent
