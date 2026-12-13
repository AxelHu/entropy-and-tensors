import OddCyclic.Cyclic

/-! # Paying the crossed projection by the unused part of the middle edge -/
namespace OddCyclic
open ClassThree
variable {F : Type*} [CommGroup F] [Finite F] [IsCyclic F]
variable (X Y Z P Q : Subgroup F)

def cross := (Y ⊓ Q) ⊔ (Z ⊓ P)
def left := (X ⊓ cross Y Z P Q) ⊔ (Y ⊓ P)
def right := (X ⊓ cross Y Z P Q) ⊔ (Z ⊓ Q)
def active := left X Y Z P Q ⊔ right X Y Z P Q
def ladder := X ⊔ (P ⊓ Q) ⊔ (Y ⊓ Z)

lemma splitEdge :
    (Y ⊔ Z) ⊓ (P ⊔ Q) ≤ cross Y Z P Q ⊔ active X Y Z P Q := by
  have a : Y ⊓ P ≤ active X Y Z P Q := (show Y ⊓ P ≤ left X Y Z P Q from le_sup_right).trans le_sup_left
  have b : Z ⊓ Q ≤ active X Y Z P Q := (show Z ⊓ Q ≤ right X Y Z P Q from le_sup_right).trans le_sup_right
  rw [distribute,inf_comm _ P,inf_comm _ Q,distribute,distribute]
  refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
  · rw [inf_comm]; exact a.trans le_sup_right
  · rw [inf_comm]; exact (show Z ⊓ P ≤ cross Y Z P Q from le_sup_right).trans le_sup_left
  · rw [inf_comm]; exact (show Y ⊓ Q ≤ cross Y Z P Q from le_sup_left).trans le_sup_left
  · rw [inf_comm]; exact b.trans le_sup_right

lemma crossLadder :
    cross Y Z P Q ⊓ ladder X Y Z P Q ≤ active X Y Z P Q := by
  have a : Y ⊓ P ≤ active X Y Z P Q := (show Y ⊓ P ≤ left X Y Z P Q from le_sup_right).trans le_sup_left
  have b : Z ⊓ Q ≤ active X Y Z P Q := (show Z ⊓ Q ≤ right X Y Z P Q from le_sup_right).trans le_sup_right
  unfold ladder
  rw [distribute,distribute]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [inf_comm]
    exact (show X ⊓ cross Y Z P Q ≤ left X Y Z P Q from le_sup_left).trans le_sup_left
  · unfold cross
    rw [inf_comm,distribute]
    refine sup_le ?_ ?_
    · exact fun _ h => a ⟨h.2.1,h.1.1⟩
    · exact fun _ h => b ⟨h.2.1,h.1.2⟩
  · unfold cross
    rw [inf_comm,distribute]
    refine sup_le ?_ ?_
    · exact fun _ h => b ⟨h.1.2,h.2.2⟩
    · exact fun _ h => a ⟨h.1.1,h.2.2⟩

lemma crossedCost (M : Subgroup F) (le : cross Y Z P Q ≤ M) :
    wt ((Y ⊔ Z) ⊓ (P ⊔ Q)) - wt (active X Y Z P Q)
      ≤ wt M - wt (ladder X Y Z P Q ⊓ M) := by
  have b := balance (cross Y Z P Q) (active X Y Z P Q)
  have a := wt_le (splitEdge X Y Z P Q)
  have c := wt_le (inf_le_inf_left (cross Y Z P Q) (crossLadder X Y Z P Q))
  rw [←inf_assoc,inf_idem] at c
  have d := loss (ladder X Y Z P Q) le
  rw [inf_comm M] at d
  linarith only [a,b,c,d]

end OddCyclic
