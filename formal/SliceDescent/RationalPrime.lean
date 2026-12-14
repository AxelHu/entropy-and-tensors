import SliceDescent.Residues
import SliceDescent.Infinite
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-! A concrete ground field of infinite imperfection degree, for every
prime p. Clear denominators, then separate the p-residue blocks. -/
namespace SliceDescent.Prime
open Finset
noncomputable section
variable {p r d : ℕ}

open MvPolynomial
variable [Fact p.Prime]

abbrev Ground (p : ℕ) [Fact p.Prime] := FractionRing (Poly p)
def param (i : Fin r) : Ground p := algebraMap (Poly p) (Ground p) (X i.val)

theorem independent_rat {x : Digits p r → Ground p}
    (h : ∑ a, weight param a * x a ^ p = 0) : x = 0 := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Poly p)) x
  have ex (a : Digits p r) : ∃ g : Poly p,
      algebraMap (Poly p) (Ground p) g = algebraMap (Poly p) (Ground p) b.val * x a := by
    rw [← Algebra.smul_def]
    exact hb a
  choose f hf using ex
  have he : ∑ a : Digits p r, (∏ i : Fin r, X i.val ^ (a i).val) * f a^p = 0 := by
    apply IsFractionRing.injective (Poly p) (Ground p)
    rw [map_zero,← mul_zero ((algebraMap (Poly p) (Ground p) b.val)^p)]
    conv_rhs => rw [← h,mul_sum]
    rw [map_sum]
    apply sum_congr rfl
    intro a _
    rw [map_mul,map_prod,map_pow,hf,mul_pow]
    simp only [map_pow,weight,param]
    exact mul_left_comm _ _ _
  have eq := independent_poly he
  have hn : algebraMap (Poly p) (Ground p) b.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Poly p) (Ground p))).mpr
      (nonZeroDivisors.ne_zero b.property)
  funext a
  have ha := hf a
  rw [eq,Pi.zero_apply,map_zero] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_left hn

theorem infinite_rat [CharP (Ground p) p] : ¬FiniteDimensional (Pows (Ground p) p) (Ground p) := by
  intro h
  let F := Pows (Ground p) p
  let m := Module.finrank F (Ground p)
  have hi : LinearIndependent F (weight (p:=p) (r:=m) (param (p:=p))) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf a
    choose x hx using fun i => RingHom.mem_fieldRange.mp (f i).property
    have hz : ∑ i, weight param i * x i^p = 0 := by
      rw [← hf]
      apply sum_congr rfl
      intro i _
      change _ = (↑(f i) : Ground p) * weight param i
      rw [mul_comm (↑(f i):Ground p)]
      exact congrArg (weight param i * ·) (hx i)
    have ha := hx a
    rw [independent_rat hz,Pi.zero_apply,map_zero] at ha
    exact Subtype.ext ha.symm
  have le : p^m ≤ m := by
    simpa only [Digits,Fintype.card_fun,Fintype.card_fin,ZMod.card] using hi.fintype_card_le_finrank
  exact (Nat.lt_two_pow_self (n:=m)).not_ge
    ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le m).trans le)

end
end SliceDescent.Prime
