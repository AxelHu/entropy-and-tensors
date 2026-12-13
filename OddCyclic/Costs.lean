import OddCyclic.Bridge

/-! # Three matching costs on the quotient and on the kernel -/
namespace OddCyclic
open ClassThree
variable {F : Type*} [CommGroup F] [Finite F]

def triple (X Y Z P Q : Subgroup F) := (X ⊔ (P ⊓ Q)) ⊓ (Y ⊓ Z)
def double (X P Q : Subgroup F) := X ⊓ (P ⊓ Q)

theorem upstairs [IsCyclic F] {A B X Y Z P Q : Subgroup F} (x : X ≤ A ⊓ B)
    (y : Y ≤ A) (z : Z ≤ B) (p : P ≤ A) (q : Q ≤ B) :
    wt X + wt Y + wt Z + wt P + wt Q - wt A - wt B ≤
    wt (triple X Y Z P Q) + wt (double X P Q) + wt (active X Y Z P Q) := by
  have i : cross Y Z P Q ≤ A ⊓ B :=
    sup_le (inf_le_inf y q) (le_inf (inf_le_right.trans p) (inf_le_left.trans z))
  have l : ladder X Y Z P Q ≤ A ⊓ B := sup_le (sup_le x (inf_le_inf p q)) (inf_le_inf y z)
  have c := crossedCost X Y Z P Q _ i
  rw [inf_eq_left.mpr l] at c
  have v := wt_le (sup_le (sup_le_sup y z) (sup_le_sup p q))
  unfold ladder at c
  unfold triple double
  linarith only [c,v,balance Y Z,balance P Q,balance A B,balance (Y ⊔ Z) (P ⊔ Q),
    balance X (P ⊓ Q),balance (X ⊔ (P ⊓ Q)) (Y ⊓ Z)]

def cap (A B C : Subgroup F) := (A ⊓ C) ⊔ (B ⊓ C)

theorem downstairs (A B C D : Subgroup F) :
    score A B C D +
    (wt (C ⊓ (A ⊔ B ⊔ D)) - wt (cap A B C)) +
    (wt (D ⊓ (A ⊔ B)) - wt (cap A B D)) +
    (wt ((A ⊔ B) ⊔ (C ⊔ D)) - wt (C ⊔ D)) = 0 := by
  have aux (V : Subgroup F) :
      wt (cap A B V) + wt (A ⊓ B ⊓ V) = wt (A ⊓ V) + wt (B ⊓ V) := by
    have t := balance (A ⊓ V) (B ⊓ V)
    rw [show (A ⊓ V) ⊓ (B ⊓ V) = A ⊓ B ⊓ V by
      ext x; simp only [Subgroup.mem_inf];tauto] at t
    exact t
  have d := balance D (A ⊔ B)
  rw [sup_comm D] at d
  have c := balance C (A ⊔ B ⊔ D)
  rw [sup_comm C,sup_assoc (A ⊔ B),sup_comm D C] at c
  unfold score
  linarith only [balance A B,aux C,aux D,balance C D,c,d]

end OddCyclic
