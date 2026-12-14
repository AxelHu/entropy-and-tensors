import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Tactic.Abel

/-! A crossed star supplies an equality wire. -/
namespace WireMoments

variable {A B H : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq H] [Fintype B]

/-- Closed neighbour registers give Kronecker deltas; the center's
orthonormal character register compares the two total charges. -/
def joint (charge : A → B → H) (a a' b b' : A) :=
  ∑ u : B, ∑ v : B,
    if a=a' ∧ b=b' ∧ u=v ∧ charge a u=charge b v then (1:ℕ) else 0

theorem crossed_star (charge : A → B → H) (full : ∀ u, Function.Injective (charge · u))
    (a a' b b' : A) :
    joint charge a a' b b' = if a=a' ∧ b=b' ∧ a=b then Fintype.card B else 0 := by
  have eqv (u v : B) :
      (a=a' ∧ b=b' ∧ u=v ∧ charge a u=charge b v) ↔
        (a=a' ∧ b=b' ∧ a=b) ∧ u=v := by
    constructor
    · rintro ⟨rfl,rfl,rfl,h⟩
      exact ⟨⟨rfl,rfl,full _ h⟩,rfl⟩
    · rintro ⟨⟨rfl,rfl,rfl⟩,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl⟩
  unfold joint
  simp only [eqv]
  by_cases e : a=a' ∧ b=b' ∧ a=b
  · rcases e with ⟨rfl,rfl,rfl⟩
    simp
  · simp [e]

section
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup H]

omit [DecidableEq A] [DecidableEq B] [DecidableEq H] [Fintype B] in
theorem plaquette (pair : A →+ B →+ H) (x p : A) (y q : B) :
    pair x y + pair p q - pair p y - pair x q = pair (x-p) (y-q) := by
  rw [map_sub pair,AddMonoidHom.sub_apply,map_sub,map_sub]
  abel

omit [DecidableEq A] [DecidableEq B] [DecidableEq H] [Fintype B] in
theorem spectator (pair : A →+ B →+ H) (x p : A) (y : B) :
    pair x y + pair p y - pair p y - pair x y = 0 := by
  rw [add_sub_cancel_right,sub_self]
end

end WireMoments
