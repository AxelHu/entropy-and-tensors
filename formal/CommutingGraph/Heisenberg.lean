import Mathlib.Algebra.Group.TypeTags.Finite
import CommutingGraph.Path
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! A family of finite Heisenberg groups, with the quotient and row sizes explicit. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

abbrev Plane (p k : ℕ) := Multiplicative ((Fin k → ZMod p) × (Fin k → ZMod p))

@[ext] structure Heis (p k : ℕ) where
  x : Fin k → ZMod p
  y : Fin k → ZMod p
  z : ZMod p

namespace Heis

variable {p k : ℕ}

instance : Group (Heis p k) where
  one := ⟨0,0,0⟩
  mul a b := ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.x ⬝ᵥ b.y⟩
  inv a := ⟨-a.x,-a.y,-a.z+a.x ⬝ᵥ a.y⟩
  one_mul a := by
    apply Heis.ext
    · exact zero_add _
    · exact zero_add _
    change 0+a.z+0 ⬝ᵥ a.y = a.z
    simp
  mul_one a := by
    apply Heis.ext
    · exact add_zero _
    · exact add_zero _
    change a.z+0+a.x ⬝ᵥ 0 = a.z
    simp
  mul_assoc a b c := by
    apply Heis.ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    change a.z+b.z+a.x ⬝ᵥ b.y+c.z+(a.x+b.x) ⬝ᵥ c.y =
        a.z+(b.z+c.z+b.x ⬝ᵥ c.y)+a.x ⬝ᵥ (b.y+c.y)
    rw [add_dotProduct,dotProduct_add];abel
  inv_mul_cancel a := by
    apply Heis.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    change -a.z+a.x ⬝ᵥ a.y+a.z+(-a.x) ⬝ᵥ a.y = 0
    rw [neg_dotProduct];abel

def coord : Heis p k ≃ Plane p k × ZMod p where
  toFun a := (Multiplicative.ofAdd (a.x,a.y),a.z)
  invFun a := ⟨a.1.toAdd.1,a.1.toAdd.2,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero p] : Fintype (Heis p k) := Fintype.ofEquiv _ coord.symm

def project : Heis p k →* Plane p k where
  toFun a := Multiplicative.ofAdd (a.x,a.y)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma commute (a b : Heis p k) : Commute a b ↔ a.x ⬝ᵥ b.y = b.x ⬝ᵥ a.y := by
  constructor
  · intro h
    have he : a.z+b.z+a.x ⬝ᵥ b.y = b.z+a.z+b.x ⬝ᵥ a.y := congrArg z h.eq
    rw [add_comm b.z a.z] at he;exact add_left_cancel he
  intro h
  apply Heis.ext
  · exact add_comm a.x b.x
  · exact add_comm a.y b.y
  change a.z+b.z+a.x ⬝ᵥ b.y = b.z+a.z+b.x ⬝ᵥ a.y
  rw [h,add_comm a.z b.z]

theorem cover (p k : ℕ) : Cover (project (p:=p) (k:=k)) := by
  refine ⟨fun a => ⟨⟨a.toAdd.1,a.toAdd.2,0⟩,rfl⟩,?_⟩
  ext a
  rw [MonoidHom.mem_ker,mem_center_iff]
  change (a.x,a.y) = (0,0) ↔ ∀ b, Commute b a
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨hx,hy⟩ b
    simp [commute,hx,hy]
  intro h
  constructor
  · funext i
    simpa using ((commute _ _).mp (h ⟨0,Pi.single i 1,0⟩)).symm
  · funext i
    simpa using (commute _ _).mp (h ⟨Pi.single i 1,0,0⟩)

def functional (a : Plane p k) : Plane p k →* Multiplicative (ZMod p) where
  toFun b := Multiplicative.ofAdd (a.toAdd.1 ⬝ᵥ b.toAdd.2 - b.toAdd.1 ⬝ᵥ a.toAdd.2)
  map_one' := by
    change a.toAdd.1 ⬝ᵥ 0 - 0 ⬝ᵥ a.toAdd.2 = 0
    simp
  map_mul' b c := by
    change a.toAdd.1 ⬝ᵥ (b.toAdd.2+c.toAdd.2) - (b.toAdd.1+c.toAdd.1) ⬝ᵥ a.toAdd.2 = _
    rw [dotProduct_add,add_dotProduct]
    change _ = (a.toAdd.1 ⬝ᵥ b.toAdd.2 - b.toAdd.1 ⬝ᵥ a.toAdd.2) +
      (a.toAdd.1 ⬝ᵥ c.toAdd.2 - c.toAdd.1 ⬝ᵥ a.toAdd.2)
    abel

lemma row_kernel (a : Plane p k) : (cover p k).rows.C a = (functional a).ker := by
  obtain ⟨x,rfl⟩ := (cover p k).surj a
  ext b
  obtain ⟨y,rfl⟩ := (cover p k).surj b
  rw [MonoidHom.mem_ker]
  change project y ∈ (cover p k).row (project x) ↔ x.x ⬝ᵥ y.y - y.x ⬝ᵥ x.y = 0
  rw [(cover p k).row_iff,commute,sub_eq_zero,eq_comm]

lemma rank_le [NeZero p] (a : Plane p k) : (cover p k).rows.rank a ≤ p := by
  rw [Rows.rank,row_kernel,Subgroup.index_ker]
  refine (Finite.card_subtype_le _).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]

lemma order (p k : ℕ) [NeZero p] : Fintype.card (Plane p k) = p^k*p^k := by
  rw [Fintype.card_multiplicative,Fintype.card_prod,Fintype.card_fun,
    ZMod.card,Fintype.card_fin]

end Heis

end CommutingGraph
