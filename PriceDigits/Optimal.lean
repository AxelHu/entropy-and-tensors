import PriceDigits.Greedy
import MatchTPP.Sharp

/-! A full maximum-price theorem for zero-sum-free sequences in abelian p-groups. -/
noncomputable section
namespace PriceDigits
open MatchTPP Multiplicative

variable {J W : Type*} [Fintype J] [AddCommGroup W] {p : ℕ} [Fact p.Prime] {n : ℕ}

def zeroFree (g : J → W) (m : J → ℕ) : Prop :=
  ∀ a : J → ℕ, a ≤ m → ∑ i, a i • g i = 0 → ∀ j, a j = 0

lemma Box.free {g : J → W} {m : J → ℕ} (h : Box g m) : zeroFree g m := by
  intro a le z j
  have ae := h a 0 le (fun _ => Nat.zero_le _) (by simpa using z)
  simp [ae]

lemma survive (p : ℕ) {f : J → W} (h : FreeSum f) :
    IsUnit ((∏ i, inc (AddMonoidAlgebra.of (ZMod p) W) (f i)).coeff 0) := by
  classical
  simp only [inc,sub_eq_add_neg]
  rw [Fintype.prod_add]
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single ∅]
  · rw [Finset.prod_empty, one_mul,Finset.prod_const,neg_one_pow_eq_ite]
    split
    · change IsUnit (AddMonoidAlgebra.single 0 (1 : ZMod p) (0 : W))
      simp
    · rw [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply]
      change IsUnit (-(AddMonoidAlgebra.single 0 (1 : ZMod p) (0 : W)))
      simp
  · intro s _ ne
    have nz : ∑ i ∈ s, f i ≠ 0 := fun hh => ne (h _ hh)
    rw [← map_prod,← ofAdd_sum,Finset.prod_const,neg_one_pow_eq_ite]
    split
    · rw [mul_one]
      change AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : ZMod p) (0 : W) = 0
      rw [AddMonoidAlgebra.single_apply,if_neg nz]
    · rw [mul_neg_one,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply]
      change -(AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : ZMod p) (0 : W)) = 0
      rw [AddMonoidAlgebra.single_apply,if_neg nz,neg_zero]
  · simp

theorem optimal [LinearOrder J] {w : J → ℝ} (pos : ∀ i, 0 < w i)
    {g : J → W} (hn : 0 < n) (ann : ∀ i, (p^n) • g i = 0) :
    zeroFree g (greedy p n g w) ∧
    ∀ a, zeroFree g a → cost w a ≤ cost w (greedy p n g w) := by
  refine ⟨(box pos ann).free,?_⟩
  intro a h
  letI : CharP (Alg p W) p := MatchTPP.charP
  apply upper (AddMonoidAlgebra.of (ZMod p) W) pos hn ann a
  have e := survive p (repeat_free g a h)
  rw [Fintype.prod_sigma] at e
  intro hz
  simp [hz] at e

end PriceDigits
