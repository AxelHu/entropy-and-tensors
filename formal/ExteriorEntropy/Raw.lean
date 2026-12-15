import ExteriorEntropy.Alternative
import FactorialThreshold.Sharp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable [FiniteDimensional K V] {L : ℝ}

def raw (s : Finset (Submodule K V)) (r k : ℕ) (L : ℝ) : ℝ :=
  (r:ℝ)*volume s k / r.choose k - r - L*((width s:ℝ)-r)

lemma raw_eq (hs : uniform s r) (hr : k+1 ≤ r) (L : ℝ) :
    raw s r (k+1) L = (pressure s r (k+1):ℝ) / r.choose (k+1) +
      (1-L)*((width s:ℝ)-r) := by
  have he := congrArg (fun z : ℕ => (z:ℝ)) (pressure_eq hs k)
  push_cast at he
  have hC : (0:ℝ) < r.choose (k+1) := by exact_mod_cast Nat.choose_pos hr
  unfold raw
  rw [←he,add_div,mul_div_cancel_right₀ _ hC.ne']
  ring

lemma raw_pos (hs : uniform s r) (hne : s.Nonempty) (hr : k+1 ≤ r) (hL : L ≤ 1) :
    0 ≤ raw s r (k+1) L := by
  have hw : (r:ℝ) ≤ width s := by exact_mod_cast width_at_least hs hne
  rw [raw_eq hs hr]
  exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hw))

lemma raw_mono (hs : uniform s r) (ht : t ⊆ s) (hr : k+1 ≤ r) (hL : L ≤ 1) :
    raw t r (k+1) L ≤ raw s r (k+1) L := by
  have hw : (width t:ℝ) ≤ width s := by exact_mod_cast width_mono ht
  rw [raw_eq hs hr,raw_eq (show uniform t r from fun _ h => hs _ (ht h)) hr]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity))
    (mul_le_mul_of_nonneg_left (sub_le_sub hw le_rfl) (sub_nonneg.mpr hL))
  exact_mod_cast pressure_mono ht hs k

lemma choose_ratio (hr : 0 < r) (k : ℕ) :
    (r:ℝ)*((r-1).choose k:ℝ) = ((r.choose (k+1):ℝ))*(k+1:ℝ) := by
  have e := Nat.add_one_mul_choose_eq (r-1) k
  rw [Nat.sub_add_cancel hr] at e
  exact_mod_cast e

omit [FiniteDimensional K V] in
lemma batch_raw (hr : k+2 ≤ r) (hL : L ≤ 1) (hb : batchPrice s r k a d) :
    ((k+2:ℝ)*a-L)*d ≤ raw s r (k+2) L := by
  have hd : (r:ℝ) + d ≤ width s := by exact_mod_cast hb.1
  have hb' := congrArg (fun z : ℕ => (z:ℝ)) (Nat.sub_add_cancel (show d ≤ width s by
    have := hb.1;omega))
  have hh : ((width s-d:ℕ):ℝ)*r.choose (k+2) +
        (r:ℝ)*(d*(a*((r-1).choose (k+1):ℝ))) ≤ r*volume s (k+2) := by
    exact_mod_cast hb.2
  have hC : (0:ℝ) < r.choose (k+2) := by exact_mod_cast Nat.choose_pos hr
  have he := choose_ratio (by omega : 0 < r) (k+1)
  rw [Nat.cast_succ] at he
  dsimp only at hb'
  rw [Nat.cast_add] at hb'
  unfold raw
  rw [le_sub_iff_add_le,le_sub_iff_add_le,le_div_iff₀ hC]
  linarith only [hh,congrArg (fun x : ℝ => x*r.choose (k+2)) hb',
    congrArg (fun x : ℝ => (d:ℝ)*a*x) he,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hd)) hC.le]

omit [FiniteDimensional K V] in
lemma pivot_raw {Y Z : Finset (Submodule K W)} {z : ℝ}
    (hr : k+2 ≤ r) (hw : width s = width Y+1)
    (hv : volume Y (k+2) + volume Z (k+1) ≤ volume s (k+2))
    (hz : ((r-1:ℕ):ℝ)*z ≤ raw Z (r-1) (k+1) 0) (L : ℝ) :
    raw Y r (k+2) L + (k+2-L+(k+2:ℝ)*z) ≤ raw s r (k+2) L := by
  have hC : (0:ℝ) < r.choose (k+2) := by exact_mod_cast Nat.choose_pos hr
  have hc : (0:ℝ) < (r-1).choose (k+1) := by
    exact_mod_cast Nat.choose_pos (show k+1 ≤ r-1 by omega)
  have hp : (0:ℝ) < (r-1:ℕ) := by exact_mod_cast (show 0 < r-1 by omega)
  unfold raw at hz ⊢
  rw [zero_mul,sub_zero,le_sub_iff_add_le,le_div_iff₀ hc] at hz
  have hz' : (z+1)*((r-1).choose (k+1):ℝ) ≤ volume Z (k+1) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hz]
  have he := choose_ratio (by omega : 0 < r) (k+1)
  rw [Nat.cast_succ] at he
  have hv' : (volume Y (k+2):ℝ) + volume Z (k+1) ≤ volume s (k+2) := by
    exact_mod_cast hv
  rw [hw,Nat.cast_succ]
  apply le_of_mul_le_mul_right _ hC
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ hC.ne']
  linarith only [mul_le_mul_of_nonneg_left (le_trans (add_le_add_right hz' _) hv')
      (Nat.cast_nonneg (α := ℝ) r),congrArg (fun x => (z+1)*x) he]

end ExteriorEntropy
end
