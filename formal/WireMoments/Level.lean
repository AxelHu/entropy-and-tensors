import FourCopies.Silence
import Mathlib.Data.ZMod.Basic

/-! Exact vanishing levels, without evaluating any trigonometric functions. -/
namespace WireMoments
open FourCopies

abbrev Cyc (k : ℕ) := ZMod (2^(k+1))

def weighted (j : ℕ) {k : ℕ} (x : Cyc k) := 2^j * x*x

theorem polar (j : ℕ) {k : ℕ} (a b : Cyc k) :
    diff (weighted j) a b = 2^(j+1)*a*b := by
  unfold diff weighted
  ring

theorem quadratic (j k : ℕ) : Quad (@weighted j k) := by
  intro z x y
  rw [polar,polar,polar,mul_add]

theorem radical {j k : ℕ} {χ : AddChar (Cyc k) ℂ} (faithful : ∀ x, χ x=1 ↔ x=0)
    {a : Cyc k} : Rad (weighted j) χ a ↔ 2^(j+1)*a=0 := by
  unfold Rad
  simp only [faithful,polar]
  constructor
  · intro h
    simpa using h 1
  · intro h x
    rw [h,zero_mul]

theorem twice {j k : ℕ} (h : j<k) {x : Cyc k} (d : 2^(j+1)*x=0) :
    ∃ w, x = 2*w := by
  have d' : ((2^(j+1)*x.val : ℕ) : Cyc k)=0 := by
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val,d]
  have b := (ZMod.natCast_eq_zero_iff _ _).mp d'
  have p := dvd_trans (pow_dvd_pow 2 (by omega : j+1+1≤k+1)) b
  rw [pow_succ] at p
  obtain ⟨u,hu⟩ := (Nat.dvd_of_mul_dvd_mul_left (by positivity) p)
  use u
  rw [← ZMod.natCast_zmod_val x,hu,Nat.cast_mul,Nat.cast_ofNat]

theorem large {k j : ℕ} (h : k<j) : (2^j:Cyc k) = 0 := by
  simpa using (ZMod.natCast_eq_zero_iff (2^j) (2^(k+1))).mpr
    (pow_dvd_pow 2 (Nat.succ_le_iff.mpr h))

theorem level_iff (j k : ℕ) (χ : AddChar (Cyc k) ℂ) (faithful : ∀ x, χ x=1 ↔ x=0) :
    freq (weighted j) χ = 0 ↔ j=k := by
  have h := support (quadratic j k) χ
  constructor
  · intro z
    by_contra neq
    refine (h.mpr ?_) z
    intro a ha
    apply (faithful _).mpr
    unfold weighted
    rcases lt_or_gt_of_ne neq with lt|gt
    · have e := (radical faithful).mp ha
      obtain ⟨w,hw⟩ := twice lt e
      calc
        _ = (2^(j+1)*a)*w := by rw [hw]; ring
        _ = 0 := by rw [e,zero_mul]
    · rw [large gt,zero_mul,zero_mul]
  · rintro rfl
    by_contra nz
    have u : Rad (weighted j) χ 1 := (radical faithful).mpr (by
      rw [large (lt_add_one j),zero_mul])
    have p := (faithful _).mp (h.mp nz _ u)
    have v : ((2^j:ℕ):Cyc j)=0 := by simpa [weighted] using p
    have w := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).mp v)
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) (lt_add_one j))) w

end WireMoments
