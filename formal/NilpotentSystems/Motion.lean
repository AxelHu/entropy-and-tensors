import NilpotentSystems.Scalars

/-! The finite group of polynomial translations. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

@[ext]
structure Motion (d : ℕ) (X A : Type) [AddCommGroup X] [AddCommGroup A] where
  base : X
  value : X → A
  poly : Poly d value

namespace Motion
variable {d : ℕ} {X A : Type} [AddCommGroup X] [AddCommGroup A]

instance [Finite X] [Finite A] : Finite (Motion d X A) :=
  Finite.of_injective (fun f => (f.base,f.value)) (by
    intro a b h
    exact Motion.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

instance : Mul (Motion d X A) where
  mul f g := ⟨f.base+g.base,fun z => f.value z + g.value (z+f.base),
    f.poly.add (g.poly.affine (AddMonoidHom.id _) f.base)⟩

instance : One (Motion d X A) where
  one := ⟨0,fun _ => 0,poly_const _ _⟩

instance : Inv (Motion d X A) where
  inv f := ⟨-f.base,fun z => -f.value (z+ -f.base),by
    simpa using (poly_const d (0:A)).sub (f.poly.affine (AddMonoidHom.id _) (-f.base))⟩

@[simp] lemma base_mul (f g : Motion d X A) : (f*g).base = f.base + g.base := rfl
@[simp] lemma value_mul (f g : Motion d X A) (z : X) :
    (f*g).value z = f.value z + g.value (z+f.base) := rfl
@[simp] lemma base_one : (1 : Motion d X A).base = 0 := rfl
@[simp] lemma value_one (z : X) : (1 : Motion d X A).value z = 0 := rfl
@[simp] lemma base_inv (f : Motion d X A) : (f⁻¹).base = - f.base := rfl
@[simp] lemma value_inv (f : Motion d X A) (z : X) :
    (f⁻¹).value z = -f.value (z+ -f.base) := rfl

instance : Group (Motion d X A) where
  mul_assoc f g h := by ext <;> simp [add_assoc]
  one_mul f := by ext <;> simp
  mul_one f := by ext <;> simp
  inv_mul_cancel f := by ext <;> simp

lemma base_comm (f g : Motion d X A) : (⁅f,g⁆).base = 0 := by
  simp only [commutatorElement_def,base_mul,base_inv];abel

lemma value_comm (f g : Motion d X A) :
    (⁅f,g⁆).value = fun z => diff g.value f.base z - diff f.value g.base z := by
  funext z
  simp only [commutatorElement_def,value_mul,base_mul,value_inv,base_inv,diff]
  rw [show z+(f.base+g.base)+ -f.base = z+g.base by abel,
      show z+(f.base+g.base+ -f.base)+ -g.base = z by abel]
  abel

end Motion

end NilpotentSystems
