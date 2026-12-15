import MarkedComplexity.Rows

namespace MarkedComplexity
open Finset

def Ident (x : V) : Prop :=
  2 * bit (read mark x) = ∑ j, coeff j * bit (read (row j) x)

instance (x : V) : Decidable (Ident x) := by unfold Ident; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem parity (x : V) : Ident x := by
  have h : ∀ a b c d e f : F, Ident ![a,b,c,d,e,f] := by decide +kernel
  have he : x = ![x 0,x 1,x 2,x 3,x 4,x 5] := by ext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ _ _ _

end MarkedComplexity
