import DiagonalDimension.Gaussian

/-! A rectangular Fourier kernel and dimension-only phase bounds. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I : Type*} [Fintype I] (q : I → ℕ)

def Dsize (I : Type*) [Fintype I] := (Fintype.card I:ℝ) + 1

lemma Dsize_pos (I : Type*) [Fintype I] : 0 < Dsize I := by unfold Dsize;positivity

def test (q : I → ℕ) (m : I → ℝ) (x : I → ℝ) :=
  ∑ i, m i / (Dsize I * q i) * x i

def natFreq (m : Freq q) (i : I) : ℝ := (m i).val

def ray (m : Freq q) (x : I → ℝ) := test q (natFreq q m) x

lemma test_sub (m : I → ℝ) (x y : I → ℝ) :
    test q m x - test q m y = test q m (x-y) := by
  simp only [test,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma ray_sub (m n : Freq q) (x : I → ℝ) :
    ray q m x - ray q n x = test q (delta q m n) x := by
  simp only [test,ray,delta,natFreq,sub_div,sub_mul,sum_sub_distrib]

lemma test_sum {J : Type*} (S : Finset J) (m : I → ℝ) (x : J → I → ℝ) :
    test q m (∑ j ∈ S, x j) = ∑ j ∈ S, test q m (x j) := by
  simp only [test,sum_apply,mul_sum]
  rw [sum_comm]

omit [Fintype I] in
lemma delta_bound (m n : Freq q) (i : I) : |delta q m n i| ≤ q i := by
  have hm : ((m i).val:ℝ) ≤ q i := by exact_mod_cast (m i).isLt.le
  have hn : ((n i).val:ℝ) ≤ q i := by exact_mod_cast (n i).isLt.le
  rw [delta,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (m i).val,
    Nat.cast_nonneg (α:=ℝ) (n i).val]

lemma test_small (hq : ∀ i, 0 < q i) {m x : I → ℝ}
    (hm : ∀ i, |m i| ≤ q i) (hx : ∀ i, |x i| ≤ 1) :
    |test q m x| ≤ 1 := by
  have hp := Dsize_pos I
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _ : I, 1 / Dsize I) ?_ ?_)
  · refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_div,abs_of_pos (mul_pos hp (Nat.cast_pos.mpr (hq i)))]
    refine (mul_le_of_le_one_right (by positivity) (hx i)).trans ?_
    rw [div_le_div_iff₀ (mul_pos hp (Nat.cast_pos.mpr (hq i))) hp,one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hm i) hp.le
  · rw [sum_const,card_univ,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ hp]
    unfold Dsize
    linarith

def kernel (x : I → ℝ) := ‖∑ m : Freq q, wave (ray q m x)‖ ^ 2

lemma kernel_high (hq : ∀ i, 0 < q i) {x : I → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ((Fintype.card (Freq q):ℝ) / 2)^2 ≤ kernel q x := by
  have he : (Fintype.card (Freq q):ℝ) / 2 ≤ (∑ m : Freq q, wave (ray q m x)).re := by
    rw [Complex.re_sum]
    refine (show (Fintype.card (Freq q):ℝ) / 2 = ∑ _ : Freq q, (1:ℝ)/2 by
      rw [sum_const,card_univ,nsmul_eq_mul];ring).trans_le <| sum_le_sum fun m _ => ?_
    have h : |ray q m x| ≤ 1 :=
      test_small q hq (fun i => by
        rw [natFreq,abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (m i).isLt.le) hx
    rw [wave_re]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=ray q m x),abs_le.mp h]
  exact pow_le_pow_left₀ (by positivity) (he.trans (Complex.re_le_norm _)) 2

lemma kernel_eq (x : I → ℝ) :
    kernel q x = ∑ m : Freq q, ∑ n : Freq q, Real.cos (test q (delta q m n) x) := by
  simpa only [Complex.ofReal_one,one_mul,ray_sub] using
    wave_sum (fun _ => 1) (fun m : Freq q => ray q m x)

end DiagonalDimension
