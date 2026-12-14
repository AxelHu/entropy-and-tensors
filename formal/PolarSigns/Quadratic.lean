import PolarSigns.Split

/-!
Reading the possible quadratic obstruction on a symmetric residue
pairing. Cancellation is purely additive.
-/
namespace PolarSigns
variable {V K : Type*} [AddCommGroup V] [AddCommGroup K]

def quad (B : V →+ V →+ K) (t : V →+ V) (x : V) := B x (t x)

def refines (q : V → K) (B : V →+ V →+ K) :=
  ∀ x y, q (x+y) = q x + q y + B x y

theorem refine_balanced {B : V →+ V →+ K} (symm : ∀ x y, B x y = B y x)
    {t : V →+ V} (h : Complementary B t t) : refines (quad B t) B := by
  intro x y
  simp only [quad,map_add,AddMonoidHom.add_apply]
  rw [symm y (t x)]
  conv_rhs => rw [← h x y]
  abel

def SingSplit (q : V → K) (e : V →+ V) :=
  (∀ x, q (e x) = 0) ∧ (∀ x, q (x-e x) = 0)

theorem polarize {B : V →+ V →+ K} {q : V → K} (h : refines q B)
    {e : V →+ V} (s : SingSplit q e) : IsSplit B e e := by
  constructor
  · intro x y
    have eq := h (e x) (e y)
    rw [← map_add,s.1,s.1,s.1,zero_add,zero_add] at eq
    exact eq.symm
  · intro x y
    have eq := h (x-e x) (y-e y)
    rw [show x - e x + (y - e y) = (x+y) - e (x+y) by rw [map_add]; abel,
      s.2,s.2,s.2,zero_add,zero_add] at eq
    exact eq.symm

theorem binary_idempotent {B : V →+ V →+ K} (nd : Function.Injective B)
    {q : V → K}
    (h : refines q B) {e : V →+ V} :
    SingSplit q e ↔ Complementary B e e ∧ (∀ x, e (e x) = e x) ∧
      ∀ x, quad B e x = q x := by
  constructor
  · intro s
    have spl := polarize h s
    obtain ⟨e1,e2⟩ := (split_link B nd e e).mp spl
    refine ⟨e1,e2,fun x => ?_⟩
    have eq := h (x-e x) (e x)
    rw [sub_add_cancel,s.2,s.1,zero_add,zero_add,map_sub,AddMonoidHom.sub_apply,
      spl.1,sub_zero] at eq
    exact eq.symm
  · rintro ⟨e1,e2,eq⟩
    have s := (split_link B nd e e).mpr ⟨e1,e2⟩
    constructor
    · intro x
      rw [← eq,quad,e2,s.1]
    · intro x
      rw [← eq,quad,map_sub e,e2,sub_self,map_zero]

end PolarSigns
