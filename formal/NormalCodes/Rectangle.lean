import NormalCodes.Sharing

/-!
# Cartesian factorizations and idempotents

A Cartesian factorization of a finite uniform table is equivalent to a
coordinatewise isomorphism to a rectangle: mixing the left component of
one row with the right component of any other row stays inside the table.
The factors may be arbitrary sets. In particular a coordinate relabeling
need not be a homomorphism.
-/

namespace NormalCodes.Sharing
universe u
variable {J U : Type*} {X : J → Type u}

/-- The support is a rectangle in the new coordinates. -/
def ClosedMix (f : ∀ j, U → X j) (m : ∀ j, X j → X j → X j) : Prop :=
  ∀ x y, ∃ z, ∀ j, f j z = m j (f j x) (f j y)

def mix {A B D : Type*} (e : A ≃ B × D) (x y : A) : A :=
  e.symm ((e x).1,(e y).2)

@[simp] theorem mix_self {A B D : Type*} (e : A ≃ B × D) (x : A) :
    mix e x x = x := e.symm_apply_apply x

/-- Both components of the secret must be nontrivial. -/
def Rectangle (d : J) (f : ∀ j, U → X j) : Prop :=
  ∃ (Y Z : J → Type u) (e : ∀ j, X j ≃ Y j × Z j),
    Nontrivial (Y d) ∧ Nontrivial (Z d) ∧
    ClosedMix f (fun j => mix (e j))

section Idempotents

variable [∀ j, Group (X j)] {G : Type*} [Group G]

/-- A family of group idempotents that preserves the table, inducing a
nonzero, nonidentity endomorphism on the secret. -/
def HasProjector (d : J) (f : ∀ j, G →* X j) : Prop :=
  ∃ E : ∀ j, X j →* X j, (∀ j, ∀ x, E j (E j x) = E j x) ∧
    (∀ x, ∃ z, ∀ j, f j z = E j (f j x)) ∧
    (∃ t, E d t ≠ 1) ∧ (∃ t, E d t ≠ t)

variable {A : Type*} [Group A] (E : A →* A)

/-- Coordinates of a group retraction, as sets. -/
def box (h : ∀ x, E (E x) = E x) : A ≃ E.range × E.ker where
  toFun x := (E.rangeRestrict x, ⟨(E x)⁻¹ * x, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h x, inv_mul_cancel]⟩)
  invFun z := z.1.val * z.2.val
  left_inv x := mul_inv_cancel_left (E x) _
  right_inv := by
    rintro ⟨⟨x,y,rfl⟩,⟨z,hz⟩⟩
    change E z = 1 at hz
    apply Prod.ext
    · apply Subtype.ext
      change E (E y * z) = E y
      rw [map_mul,h y,hz,mul_one]
    · apply Subtype.ext
      change (E (E y * z))⁻¹ * (E y * z) = z
      rw [map_mul,h y,hz,mul_one,inv_mul_cancel_left]

theorem box_mix (h : ∀ x, E (E x) = E x) (x y : A) :
    mix (box E h) x y = E x * ((E y)⁻¹ * y) := rfl

theorem HasProjector.rectangle {d : J} {f : ∀ j, G →* X j}
    (hp : HasProjector d f) : Rectangle d (fun j => f j) := by
  obtain ⟨E,hi,he,⟨a,ha⟩,⟨b,hb⟩⟩ := hp
  refine ⟨_,_,fun j => box (E j) (hi j),?_,?_,?_⟩
  · exact ⟨⟨(E d).rangeRestrict a,1,fun h => ha (congrArg Subtype.val h)⟩⟩
  · refine ⟨⟨((box (E d) (hi d)) b).2,1,fun h => hb ?_⟩⟩
    exact inv_mul_eq_one.mp (congrArg Subtype.val h)
  · intro x y
    obtain ⟨x',hx⟩ := he x
    obtain ⟨y',hy⟩ := he y
    refine ⟨x' * (y'⁻¹ * y),fun j => ?_⟩
    simp only [map_mul,map_inv,hx,hy,box_mix]

end Idempotents
end NormalCodes.Sharing
