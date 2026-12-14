import SliceDescent.Regular
import Mathlib.FieldTheory.Finite.Basic

/-! Exponents modulo p. On zero-sum support the carries make the
diagonally rescaled group tensor descend to the ground field. -/
namespace SliceDescent.Prime
open Finset ZeroSums
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {p r d : ℕ} [Fact p.Prime]

abbrev Digits (p r : ℕ) := Fin r → ZMod p

def weight (s : Fin r → L) (a : Digits p r) := ∏ i, s i ^ (a i).val

def tensor (t : Fin r → K) (u : Fin d → Digits p r) :=
  if ∑ j, u j = 0 then ∏ i, t i ^ ((∑ j, (u j i).val) / p) else 0

variable {t : Fin r → K} {s : Fin r → L}

lemma carry (h : ∀ i, algebraMap K L (t i) = s i ^ p) :
    Pattern (weight s) (tensor (p:=p) (d:=d+1) t) := by
  intro u
  unfold tensor
  split
  · rename_i h0
    rw [map_prod]
    unfold weight
    rw [prod_comm (f:=fun j i => s i ^ (u j i).val)]
    apply prod_congr rfl
    intro i _
    have div : p ∣ ∑ j, (u j i).val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp only [Nat.cast_sum,ZMod.natCast_zmod_val,← sum_apply,h0,Pi.zero_apply]
    rw [map_pow,h,← pow_mul,Nat.mul_div_cancel' div,prod_pow_eq_pow_sum]
  · exact map_zero _

theorem ground (h : ∀ i, algebraMap K L (t i) = s i ^ p)
    (indep : Free K (weight (p:=p) s)) :
    sr K (form (tensor (p:=p) (d:=d+2) t)) = p^r := by
  rw [full (carry h) indep]
  simp [Digits,ZMod.card]

end
end SliceDescent.Prime
