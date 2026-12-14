import QuadraticTPP.Triples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A matching construction over every finite field, including characteristic two. -/
noncomputable section
namespace QuadraticTPP
open Subgroup

universe u
variable (F : Type u) [Field F] [Finite F]

lemma missing : ∃ a : F, ∀ x : F, x^2 + x ≠ a := by
  by_contra! h
  have inj : Function.Injective (fun x : F => x^2+x) :=
    Finite.injective_iff_surjective.mpr h
  have e : (-1 : F) = 0 := inj (by simp)
  simp at e

omit [Finite F] in
def binary (a : F) : Pencil (F × F) F where
  q v := v.1 ^ 2 + v.1*v.2 - a*v.2^2
  B v w := 2*v.1*w.1 + v.1*w.2 + v.2*w.1 - 2*a*v.2*w.2
  left := by intro x y z; simp only [Prod.fst_add,Prod.snd_add]; ring
  right := by intro x y z; simp only [Prod.fst_add,Prod.snd_add]; ring
  pol := by intro x y; simp only [Prod.fst_add,Prod.snd_add]; ring

omit [Finite F] in
lemma zero_binary {a : F} (ha : ∀ x : F, x^2 + x ≠ a) :
    ∀ v : F × F, (binary F a).q v = 0 → v = 0 := by
  rintro ⟨x,y⟩ h
  change x^2 + x*y - a*y^2 = 0 at h
  by_cases e : y = 0
  · subst y
    simp at h
    simp [h]
  · exfalso
    apply ha (x/y)
    field_simp
    linear_combination h

/-- The exponent is attained for every finite field size. -/
theorem attaining :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (X Y Z : Subgroup G),
      commutator G ≤ center G ∧ TPP X Y Z ∧ Nat.card G = Nat.card F ^ 5 ∧
      Nat.card X = Nat.card F ^ 2 ∧ Nat.card Y = Nat.card F ^ 2 ∧
      Nat.card Z = Nat.card F ^ 2 := by
  obtain ⟨a,ha⟩ := missing F
  let d := binary F a
  have e : Nat.card d.E = Nat.card F ^ 5 := by
    rw [d.size, Nat.card_prod]
    ring
  have h : Finite d.E := by
    have h0 : 0 < Nat.card d.E := by rw [e]; exact pow_pos Nat.card_pos _
    exact (Nat.card_pos_iff.mp h0).2
  refine ⟨d.E, inferInstance, h, d.X.range, d.Y.range, d.Z.range, d.low,
    d.tpp (zero_binary F ha), e, ?_⟩
  rw [sq, ← Nat.card_prod]
  exact d.triple_size

end QuadraticTPP
