import ExteriorEntropy.Harvest

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable [FiniteDimensional K V] [Finite K] {D Q : ℕ} {L : ℝ}

lemma log_count (hs : uniform s r) (hn : Nat.card K^n ≤ s.card) :
    n + r^2 ≤ width s*r+r := by
  have h1 := kernel_bound (A := common s) (fun H : s => H.val)
    Subtype.val_injective (fun H => common_le H.property)
    (fun H => hs _ H.property)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h1
  apply (Nat.pow_le_pow_iff_right (two_field K)).mp
  rw [pow_add,pow_two]
  exact (Nat.mul_le_mul_right _ hn).trans h1

lemma one_degree (hs : uniform s r) (hD : 2 ≤ D) (hr : 1 ≤ r) (hL : L ≤ 1)
    (hn : Nat.card K^(pad 1 r D Q+n) ≤ s.card) :
    r*score 1 D r n L ≤ raw s r 1 L := by
  have h1 := log_count hs hn
  have hp : r ≤ pad 1 r D Q := by
    unfold pad
    rw [one_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hd : (n:ℝ) + (r:ℝ)^2 ≤ width s*(r:ℝ) := by
    exact_mod_cast (by omega : n+r^2 ≤ width s*r)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hx : (r:ℝ)*density r n ≤ (width s:ℝ)-r := by
    apply le_of_mul_le_mul_left _ hr'
    rw [←mul_assoc,←sq,density,mul_div_cancel₀ _ (by positivity)]
    linarith
  have hk := keep_range hD
  have h2 : score 1 D r n L ≤ (1-L)*density r n := by
    unfold score curve
    rw [one_pow,pow_one,pow_one]
    apply (mul_le_mul_of_nonneg_left (min_le_left ..) hk.1).trans
    have ht := mul_le_of_le_one_left
      (mul_nonneg (sub_nonneg.mpr hL) (density_pos r n)) hk.2
    linarith only [ht]
  rw [raw_eq hs hr]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  linarith only [mul_le_mul_of_nonneg_left h2 hr'.le,
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hL)]

lemma high_size {m m' q : ℕ} (hq : 2 ≤ q) (hh : r+1 ≤ n)
    (hn : q^(a+n) ≤ m) (hm : m ≤ 2*(q^r*m')) :
    q^(a+(n-(r+1))) ≤ m' := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < q) (r+1))
  have he : r+1+(a+(n-(r+1))) = a+n := by omega
  rw [←pow_add,he]
  refine hn.trans (hm.trans ?_)
  rw [pow_succ',mul_assoc]
  exact Nat.mul_le_mul_right _ hq

end ExteriorEntropy
end
