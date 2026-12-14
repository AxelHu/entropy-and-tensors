import QuadraticTPP.Sylow
import QuadraticTPP.Twist
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Combining the primewise witnesses into one character. -/
noncomputable section
namespace QuadraticTPP.Form
open Subgroup

variable {G : Type*} [Group G] [Finite G] (t : Form G)

abbrev Primes (G : Type*) := ↥(Nat.card G).primeFactors

instance (p : Primes G) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩

variable (P : ∀ p : Primes G, Sylow p.val G)

def coeff (p : Primes G) : ℕ :=
  (Nat.chineseRemainder (P p).card_coprime_index 1 0).val

def slice (p : Primes G) : t.W →* (t.inside (P p).toSubgroup).W := by
  letI : (P p).toSubgroup.Normal := t.toLayer.normal_sylow (P p)
  have hp x : x ^ coeff P p ∈ (P p).toSubgroup := by
    obtain ⟨k,hk⟩ := Nat.modEq_zero_iff_dvd.mp
      (Nat.chineseRemainder (P p).card_coprime_index 1 0).property.2
    change (coeff P p) = _ at hk
    rw [hk, pow_mul]
    exact (P p).toSubgroup.pow_mem ((P p).toSubgroup.pow_index_mem x) k
  refine MonoidHom.mk' (fun x => ⟨⟨x.val ^ coeff P p, hp x.val⟩,
    t.W.pow_mem x.property _⟩) ?_
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  exact (ClassThree.toCenter (t.hi x.property) y.val).mul_pow _

def paste (χ : ∀ p : Primes G, (t.inside (P p).toSubgroup).W →* ℂ) : t.W →* ℂ :=
  ∏ p, (χ p).comp (t.slice P p)

lemma paste_c (χ : ∀ p : Primes G, (t.inside (P p).toSubgroup).W →* ℂ)
    (p : Primes G) (x y : (P p).toSubgroup) :
    t.paste P χ (t.c x.val y.val) = χ p ((t.inside (P p).toSubgroup).c x y) := by
  rw [paste, MonoidHom.finset_prod_apply, Fintype.prod_eq_single p]
  · apply congrArg (χ p)
    apply Subtype.ext
    let a := ((t.inside (P p).toSubgroup).c x y).val
    have h : a ^ coeff P p = a ^ 1 :=
      pow_eq_pow_of_modEq (Nat.chineseRemainder (P p).card_coprime_index 1 0).property.1
        (pow_card_eq_one' (x:=a))
    rw [pow_one] at h
    exact h
  · intro q hq
    have e : t.slice P q (t.c x.val y.val) = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Subgroup.disjoint_def.mp
        (IsPGroup.disjoint_of_ne _ _ (show q.val ≠ p.val from fun h => hq (Subtype.ext h))
          _ _ (P q).isPGroup' (P p).isPGroup')
      · exact (t.slice P q (t.c x.val y.val)).val.property
      · exact (P p).toSubgroup.pow_mem (ClassThree.mulComm x.property y.property) _
    exact (congrArg (χ q) e).trans (map_one _)

lemma paste_le (χ : ∀ p : Primes G, (t.inside (P p).toSubgroup).W →* ℂ)
    (p : Primes G) :
    (t.twisted (t.paste P χ)).subgroupOf (P p).toSubgroup ≤
      (t.inside (P p).toSubgroup).twisted (χ p) := by
  intro x hx y
  rw [← t.paste_c P χ p x y]
  exact hx y.val

end QuadraticTPP.Form
