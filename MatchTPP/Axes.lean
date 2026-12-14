import DigitTPP.Sets
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel

/-! Affine matching families are precisely third sets over two Heisenberg axes. -/
noncomputable section
namespace MatchTPP
open Subgroup DigitTPP

variable {U V W I : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

/-- A column singles out its own row by an affine equation. -/
def Matching {U : Type*} [AddCommMonoid U] (B : U →+ V →+ W) (x : I → U) (y : I → V) : Prop :=
  ∀ i j, B (x i) (y j) = B (x j) (y j) ↔ i = j

namespace Axes
variable (B : U →+ V →+ W)

@[ext] structure E (B : U →+ V →+ W) where
  u : U
  v : V
  w : W

instance : One (E B) := ⟨⟨0,0,0⟩⟩
instance : Mul (E B) := ⟨fun a b => ⟨a.u+b.u,a.v+b.v,a.w+b.w+B a.u b.v⟩⟩
instance : Inv (E B) := ⟨fun a => ⟨-a.u,-a.v,-a.w+B a.u a.v⟩⟩

@[simp] lemma mu (a b : E B) : (a*b).u = a.u+b.u := rfl
@[simp] lemma mv (a b : E B) : (a*b).v = a.v+b.v := rfl
@[simp] lemma mw (a b : E B) : (a*b).w = a.w+b.w+B a.u b.v := rfl
@[simp] lemma iu (a : E B) : (a⁻¹).u = -a.u := rfl
@[simp] lemma iv (a : E B) : (a⁻¹).v = -a.v := rfl
@[simp] lemma iw (a : E B) : (a⁻¹).w = -a.w+B a.u a.v := rfl
@[simp] lemma ou : (1 : E B).u = 0 := rfl
@[simp] lemma ov : (1 : E B).v = 0 := rfl
@[simp] lemma ow : (1 : E B).w = 0 := rfl

instance : Group (E B) where
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_assoc a b c := by
    ext <;> simp [add_assoc]; abel
  inv_mul_cancel a := by ext <;> simp

def π : E B →* Multiplicative (U × V) :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (a.u,a.v)) (fun _ _ => rfl)

theorem low : commutator (E B) ≤ (π B).ker ∧ (π B).ker ≤ center (E B) := by
  constructor
  · apply commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  intro x hx
  have h : (x.u,x.v) = (0,0) := hx
  rw [Prod.mk.injEq] at h
  refine mem_center_iff.mpr fun y => ?_
  apply E.ext <;> simp [h.1,h.2,add_comm]

def asProd : E B ≃ (U × V) × W :=
  ⟨fun a => ((a.u,a.v),a.w),fun a => ⟨a.1.1,a.1.2,a.2⟩,fun _ => rfl,fun _ => rfl⟩

instance [Finite U] [Finite V] [Finite W] : Finite (E B) :=
  Finite.of_equiv ((U × V) × W) (asProd B).symm

theorem size : Nat.card (E B) = Nat.card U * Nat.card V * Nat.card W := by
  rw [Nat.card_congr (asProd B),Nat.card_prod,Nat.card_prod]

def X (a : U) : E B := ⟨a,0,0⟩
def Y (b : V) : E B := ⟨0,b,0⟩
def Z (x : I → U) (y : I → V) (i : I) : E B := ⟨x i,y i,0⟩

variable (x : I → U) (y : I → V)

lemma computation (u u' : U) (v v' : V) (i j : I) :
    X B u * (X B u')⁻¹ * (Y B v * (Y B v')⁻¹) * (Z B x y i * (Z B x y j)⁻¹) = 1 ↔
      u-u' = x j - x i ∧ v-v' = y j - y i ∧ B (x i) (y j) = B (x j) (y j) := by
  rw [E.ext_iff]
  simp only [mu,mv,mw,iu,iv,iw,ou,ov,ow,X,Y,Z,zero_add,add_zero,neg_zero,
    AddMonoidHom.zero_apply,map_zero,← sub_eq_add_neg]
  rw [add_eq_zero_iff_eq_neg,neg_sub,add_eq_zero_iff_eq_neg,neg_sub]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  rw [h]
  simp [sub_eq_add_neg]
  abel_nf
  simp only [neg_one_zsmul,← sub_eq_add_neg,sub_eq_zero]
  exact eq_comm

theorem equivalence : UniqueTriple (X B) (Y B) (Z B x y) ↔ Matching B x y := by
  constructor
  · intro t i j
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    exact (t (x j) (x i) (y j) (y i) i j
      ((computation _ _ _ _ _ _ _ _ _).mpr ⟨rfl,rfl,h⟩)).2.2
  intro h u u' v v' i j t
  obtain ⟨hu,hv,he⟩ := (computation _ _ _ _ _ _ _ _ _).mp t
  obtain rfl := (h i j).mp he
  simpa [sub_eq_zero] using And.intro hu hv

end Axes
end MatchTPP
