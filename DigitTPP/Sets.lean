import Mathlib.Algebra.Group.Basic

/-! The subset triple product property, written with indexing types. -/
namespace DigitTPP
variable {G : Type*} [Group G]
variable {I J K : Type*}

/-- Indexed subsets. Injectivity of each map is automatic when all types are inhabited. -/
def UniqueTriple (x : I → G) (y : J → G) (z : K → G) : Prop :=
  ∀ i i' j j' k k', (x i * (x i')⁻¹) * (y j * (y j')⁻¹) * (z k * (z k')⁻¹) = 1 →
    i = i' ∧ j = j' ∧ k = k'

end DigitTPP
