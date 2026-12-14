import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! Triangular probing for an alternating bi-homomorphism. -/
noncomputable section
namespace CharacterProfile
open Finset
open scoped Classical
variable {G W : Type*} [Group G] [AddCommGroup W]

structure Pairing (G W : Type*) [Group G] [AddCommGroup W] where
  val : G → G → W
  left : ∀ x y z, val (x*y) z = val x z + val y z
  skew : ∀ x y, val x y = -val y x

namespace Pairing
variable (b : Pairing G W)

@[simp] lemma one (x : G) : b.val 1 x = 0 := by
  have a := b.left 1 1 x
  rw [one_mul] at a
  exact left_eq_add.mp a

@[simp] lemma inv (x y : G) : b.val x⁻¹ y = -b.val x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← b.left,inv_mul_cancel,b.one]

lemma right (x y z : G) : b.val x (y*z) = b.val x y + b.val x z := by
  rw [b.skew,b.left,neg_add,b.skew x y,b.skew x z]

lemma power (x y : G) (n : ℤ) : b.val (x^n) y = n • b.val x y := by
  let f := MonoidHom.mk' (fun x => Multiplicative.ofAdd (b.val x y))
    (fun x z => congrArg Multiplicative.ofAdd (b.left x z y))
  exact congrArg Multiplicative.toAdd (map_zpow f x n)

def quiet (S : Finset G) (x : G) := ∀ y ∈ S, b.val x y = 0

def reach (S : Finset G) := AddSubgroup.closure {w | ∃ x y, b.quiet S x ∧ b.val x y = w}

def inside (S : Finset G) :=
  AddSubgroup.closure {w | ∃ x y, b.quiet S x ∧ b.quiet S y ∧ b.val x y = w}

variable {E : Type*} [LinearOrder E] (f : E → G)

def ready (i : E) (z : W) (x : G) :=
  b.val x (f i) = z ∧ ∀ j, j < i → b.val x (f j) = 0

def rep (i : E) (z : W) :=
  if h : ∃ x, b.ready f i z x then h.choose else 1

lemma rep_before (i : E) (z : W) {j : E} (h : j < i) :
    b.val (b.rep f i z) (f j) = 0 := by
  unfold rep
  split
  · rename_i ok
    exact ok.choose_spec.2 j h
  · simp

theorem expand (S : Finset E) (cut : ∀ i ∈ S, ∀ j, j < i → j ∈ S) (x : G) :
    ∃ (y : G) (u : E → W), (∀ i ∈ S, b.val y (f i) = 0) ∧
       ∀ z, b.val x z = (∑ i ∈ S, b.val (b.rep f i (u i)) z) + b.val y z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨x,fun _ => 0,by simp,by simp⟩
    obtain ⟨i,hi,best⟩ := S.exists_max_image id ne
    have closed : ∀ j ∈ S.erase i, ∀ k, k < j → k ∈ S.erase i := by
      intro j hj k lt
      obtain ⟨_,hj⟩ := mem_erase.mp hj
      exact mem_erase.mpr ⟨(lt_of_lt_of_le lt (best j hj)).ne,cut j hj k lt⟩
    obtain ⟨y,u,hq,hy⟩ := ih _ (erase_ssubset hi) closed
    let v := b.val y (f i)
    let r := b.rep f i v
    have ok : ∃ a, b.ready f i v a := ⟨y,rfl,fun j hj =>
      hq j (mem_erase.mpr ⟨hj.ne,cut i hi j hj⟩)⟩
    have hr : b.val r (f i) = v := by
      unfold r rep
      rw [dif_pos ok]
      exact ok.choose_spec.1
    refine ⟨r⁻¹*y,Function.update u i v,?_,?_⟩
    · intro j hj
      rw [b.left,b.inv]
      by_cases e : j = i
      · subst j; rw [hr]; exact neg_add_cancel _
      · have lt : j < i := lt_of_le_of_ne (best j hj) e
        rw [hq _ (mem_erase.mpr ⟨e,hj⟩),show b.val r (f j) = 0 from
          b.rep_before f i v lt,neg_zero,add_zero]
    · intro z
      rw [hy,b.left,b.inv,← sum_erase_add _ _ hi,Function.update_self]
      have same :
          ∑ j ∈ S.erase i, b.val (b.rep f j (Function.update u i v j)) z =
          ∑ j ∈ S.erase i, b.val (b.rep f j (u j)) z := by
        refine sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [same,add_assoc,← add_assoc (b.val (b.rep f i v) z)]
      unfold r
      rw [add_neg_cancel,zero_add]

end Pairing
end CharacterProfile
