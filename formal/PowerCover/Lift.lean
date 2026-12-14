import PowerCover.Fiber
import PowerCover.Thick
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi

/-! Turning an abelian quotient into an internal power map by central base change. -/
noncomputable section
namespace PowerCover
universe u
variable {B A : Type u} [Group B] [CommGroup A] [Finite B] [Fintype A]

def Covered (H : Type u) [Group H] :=
  ∃ (G : Type u) (_ : Group G) (_ : Finite G) (s : List ℕ) (π : G →* H),
    Laws s G ∧ Function.Surjective π

theorem thicken (f : B →* A) {s : List ℕ} (h : Laws s f.ker) :
    ∃ (D : Type u) (_ : CommGroup D) (_ : Finite D) (g : D →* A),
      Function.Surjective g ∧ Laws (Nat.card B :: s) (fiber f g) := by
  classical
  let e := Nat.card B
  haveI : NeZero e := ⟨Nat.card_pos.ne'⟩
  haveI : NeZero (e * Nat.card A) := ⟨Nat.mul_ne_zero (NeZero.ne _) Nat.card_pos.ne'⟩
  let D := Box A e
  haveI : Finite (ZMod (e * Nat.card A)) := inferInstance
  haveI : Finite (Multiplicative (ZMod (e * Nat.card A))) :=
    (inferInstance : Finite (ZMod (e * Nat.card A)))
  let g := thick A e
  refine ⟨D, inferInstance, inferInstance, g, thick_onto A e, ?_⟩
  intro x y
  apply reflect (fiber f g).subtype (fiber f g).subtype_injective
  change test (e :: s) x.val y.val
  rw [test]
  have eq (z : B × D) : z^e = (1,z.2^e) := Prod.ext pow_card_eq_one' rfl
  rw [eq,eq,eq]
  refine ⟨Prod.ext (one_mul _).symm (mul_pow _ _ _), Prod.ext rfl (mul_comm _ _), ?_⟩
  have mem (z : fiber f g) (hz : ((1 : B), z.val.2^e) = (1 : B × D)) : z.val.1 ∈ f.ker :=
    (show f z.val.1 = g z.val.2 from z.property).trans
      (thick_kills A e z.val.2 (congrArg Prod.snd hz))
  intro hx hy
  exact pair _ _ _ (forward f.ker.subtype f.ker.subtype_injective _ _ _
    (h ⟨x.val.1,mem x hx⟩ ⟨y.val.1,mem y hy⟩)) (comm_laws _ (fun u v : D => mul_comm u v) _ _)

theorem lifted (f : B →* A) {s : List ℕ} (h : Laws s f.ker) : Covered B := by
  obtain ⟨D,_,_,g,ont,ok⟩ := thicken f h
  exact ⟨fiber f g, inferInstance, inferInstance, _, left f g, ok, left_surjective f g ont⟩

end PowerCover
