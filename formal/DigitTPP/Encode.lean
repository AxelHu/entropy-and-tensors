import DigitTPP.Wheel

/-! Encoding integer blocks in a cyclic group. -/
noncomputable section
namespace DigitTPP
variable {B r : ℕ} [NeZero r]

instance cyc_fintype : Fintype (Cyc r) := (inferInstance : Fintype (ZMod r))

def enc (h : 1 < B) : (Cyc r → ℤ) →+ R B r where
  toFun x := ∑ t, scale r h t * x t
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

lemma equivariant (h : 1 < B) (a : Cyc r) (x : Cyc r → ℤ) :
    enc h (fun t => x (a⁻¹*t)) = scale r h a * enc h x := by
  change ∑ t, scale r h t * (x (a⁻¹*t) : R B r) =
    scale r h a * ∑ t, scale r h t * (x t : R B r)
  rw [Finset.mul_sum]
  symm
  exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (by intro t; simp [mul_assoc])

def eval (B : ℕ) (x : Cyc r → ℤ) : ℤ := ∑ t, (B:ℤ)^t.toAdd.val * x t

lemma multiples (h : 1 < B) (x : Cyc r → ℤ) (e : enc h x = 0) :
    (width B r : ℤ) ∣ eval B x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [eval,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  exact e

end DigitTPP
