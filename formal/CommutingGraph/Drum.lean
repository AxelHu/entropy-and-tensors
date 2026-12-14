import CommutingGraph.Balls
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.Abel

/-! Cyclic shifts give the vertex factor at every integer, without a prime congruence. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

@[ext] structure Drum (m k : ℕ) where
  f : ZMod m → ZMod k
  a : ZMod m

namespace Drum

variable {m k : ℕ}

instance : Group (Drum m k) where
  one := ⟨0,0⟩
  mul x y := ⟨fun i => x.f i + y.f (i+x.a),x.a+y.a⟩
  inv x := ⟨fun i => -x.f (i-x.a),-x.a⟩
  one_mul x := by
    apply Drum.ext
    · funext i;change 0+x.f (i+0) = _;simp
    exact zero_add _
  mul_one x := by
    apply Drum.ext
    · funext i;exact add_zero _
    exact add_zero _
  mul_assoc x y z := by
    apply Drum.ext
    · funext i
      change x.f i + y.f (i+x.a) + z.f (i+(x.a+y.a)) =
        x.f i + (y.f (i+x.a) + z.f (i+x.a+y.a))
      simp only [add_assoc]
    exact add_assoc _ _ _
  inv_mul_cancel x := by
    apply Drum.ext
    · funext i;change -x.f (i-x.a) + x.f (i+ -x.a) = 0
      simp [sub_eq_add_neg]
    exact neg_add_cancel _

def project : Drum m k →* Multiplicative (ZMod m) where
  toFun x := Multiplicative.ofAdd x.a
  map_one' := rfl
  map_mul' _ _ := rfl

def base (m k : ℕ) := (project (m:=m) (k:=k)).ker

lemma mem_base (x : Drum m k) : x ∈ base m k ↔ x.a = 0 := Iff.rfl

lemma commute_base (x y : Drum m k) (hx : x ∈ base m k) (hy : y ∈ base m k) :
    ⁅x,y⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  apply Drum.ext
  · funext i
    change x.f i + y.f (i+x.a) = y.f i + x.f (i+y.a)
    simp [(mem_base _).mp hx,(mem_base _).mp hy,add_comm]
  exact add_comm _ _

variable [NeZero m] [NeZero k]

instance : Fintype (Drum m k) :=
  Fintype.ofEquiv ((ZMod m → ZMod k) × ZMod m)
    ⟨fun z => ⟨z.1,z.2⟩,fun z => (z.f,z.a),fun _ => rfl,fun _ => rfl⟩

lemma base_index (m k : ℕ) [NeZero m] :
    (base m k).index = m := by
  have hs : Function.Surjective (project (m:=m) (k:=k)) :=
    fun x => ⟨⟨0,x.toAdd⟩,rfl⟩
  rw [base,Subgroup.index_ker,MonoidHom.range_eq_top.mpr hs,
    Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_eq_fintype_card,
    Fintype.card_multiplicative,ZMod.card]

end Drum

end CommutingGraph
