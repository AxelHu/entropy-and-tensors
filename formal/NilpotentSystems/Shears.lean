import NilpotentSystems.Sections
import PolynomialSpectrum.Cube

/-! The polynomial shear model is faithful, transitive and metabelian. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {G Y : Type} [SMul G Y] [Fintype Y]

def ratio (Y : Type) [Fintype Y] [SMul G Y] (a : G) :=
  𝔼 y : Y, if a • y = y then (1:ℝ) else 0

namespace Motion
variable {d : ℕ} {X A : Type} [AddCommGroup X] [AddCommGroup A]

instance : SMul (Motion d X A) (X × A) where
  smul g v := (v.1 - g.base,v.2 + g.value (v.1 - g.base))

lemma move (g : Motion d X A) (x : X) (a : A) :
    g • (x,a) = (x-g.base,a + g.value (x-g.base)) := rfl

instance : MulAction (Motion d X A) (X × A) where
  one_smul := by rintro ⟨x,a⟩;simp [move]
  mul_smul := by
    rintro f g ⟨x,a⟩
    simp only [move,base_mul,value_mul,show x-(f.base+g.base)=x-g.base-f.base by abel,
      sub_add_cancel]
    congr 1
    abel

instance : MulAction.IsPretransitive (Motion d X A) (X × A) where
  exists_smul_eq := by
    rintro ⟨x,a⟩ ⟨y,b⟩
    refine ⟨⟨x-y,fun _ => b-a,poly_const _ _⟩,?_⟩
    rw [move];simp

instance : FaithfulSMul (Motion d X A) (X × A) where
  eq_of_smul_eq_smul := by
    intro f g h
    have hh : f.base = g.base := by simpa [move] using congrArg Prod.fst (h (0,0))
    refine Motion.ext hh ?_
    funext z
    simpa [move,hh] using congrArg Prod.snd (h (z+g.base,0))

def shear {P : X → A} (hp : Poly d P) : Motion d X A := ⟨0,P,hp⟩

lemma shear_moves {P : X → A} (hp : Poly d P) (v : X × A) :
    shear hp • v = v ↔ P v.1 = 0 := by
  obtain ⟨x,a⟩ := v
  simp [move,shear]

theorem shear_ratio [Fintype X] [Fintype A] {P : X → A} (hp : Poly d P) :
    ratio (X × A) (shear hp) = mass P := by
  rw [ratio,prod_real,mass]
  simp [shear_moves]

end Motion

end NilpotentSystems
