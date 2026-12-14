import ReplicaBounds.AnchorSign

/-!
In the quaternary chart closure under multiplication by ω sends
(x,z) to (z,x+z). Isotropy against this rotated vector turns
the Pauli cocycle into the polarization of a local function.
-/
namespace ReplicaBounds
open Finset Pauli Trade
variable {I : Type*} [Fintype I]

def axesPhase (x z : I → Bit) : ZMod 4 := ∑ i, (digit (x i)+digit (z i))

theorem local_cocycle (x z y w : I → Bit)
    (rotated : bitDot z w + bitDot (x+z) y = 0) :
    axesPhase (x+y) (z+w) =
      axesPhase x z + axesPhase y w + dbl (bitDot z y) := by
  have rel : bitDot x y + bitDot z w = bitDot z y := by
    have p : bitDot (x+z) y = bitDot x y + bitDot z y := by
      simp [bitDot,add_mul,sum_add_distrib]
    rw [p] at rotated
    exact (by decide : ∀ a b c : Bit, b+(a+c)=0 → a+b=c) _ _ _ rotated
  rw [← rel,show ∀ a b, dbl (a+b)=dbl a+dbl b from by decide]
  have d (a b : I → Bit) :
      ∑ i, digit (a i+b i) = ∑ i, digit (a i) + ∑ i, digit (b i) + dbl (bitDot a b) :=
    by simpa [wt,d,bitDot] using wt_add (fun _ => 1) (fun _ => Or.inl rfl) a b
  unfold axesPhase
  simp only [Pi.add_apply,sum_add_distrib,d]
  abel

theorem doubled_chart (X : Type*) [AddCommGroup X]
    (x z : X →+ (I → Bit)) (q : X → ZMod 4)
    (pol : ∀ u v, q (u+v)=q u+q v+dbl (bitDot (z u) (x v)))
    (iso : ∀ u v, bitDot (z u) (z v)+bitDot (x u+z u) (x v)=0) :
    ∃ χ : X →+ ZMod 4, ∀ u, q u = axesPhase (x u) (z u) + χ u := by
  let χ := fun u => q u - axesPhase (x u) (z u)
  have add (u v : X) : χ (u+v) = χ u + χ v := by
    unfold χ
    rw [pol,map_add,map_add,local_cocycle _ _ _ _ (iso u v)]
    abel
  exact ⟨AddMonoidHom.mk' χ add,fun u => (add_sub_cancel _ _).symm⟩

end ReplicaBounds
