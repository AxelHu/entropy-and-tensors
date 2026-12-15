import PlanarStar.CellDet
import PlanarStar.Transfer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

open Finset Matrix
namespace PlanarStar
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 10000

private lemma ijdet (w : ℕ) (p : Site) (hb : p.b = ((2:ℕ)^w:ℕ))
    (h : 0 < checkdet w 47 35) : (intCell p).det = checkdet w 47 35 := by
  let m : ZArray := fun i j => Poly.val (Int.ofNat (1 <<< w)) (Int.ofNat (1 <<< (w*47)))
    (Int.ofNat (1 <<< (w*47*35))) (Poly.coef (perm i) (perm j))
  have he : intCell p = block 10 m := by
    ext i j
    simp only [intCell, block, Matrix.of_apply, atCell, m, hb, Nat.shiftLeft_eq,
      one_mul, Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_assoc]
    rfl
  rw [he]
  have h' : run 9 m 1 ≠ 0 := h.ne'
  have hh := run_eq_det 9 m 1 h'
  rwa [one_pow,one_mul] at hh

theorem chamber_det (p : Site) (hu : 0 < p.u) (hv : 0 < p.v) (ht : 0 < p.t)
    (hb : p.b = radix) : 0 < (realCell p).det := by
  have e := determinant_expands p
  rw [ijdet 384 p hb exact_sign.1] at e
  exact transfer p hu hv ht hb _ _ exact_sign.1 exact_sign.2 e

theorem chamber_zero (p : Site) (hu : 0 < p.u) (hv : 0 < p.v) (ht : 0 < p.t)
    (hb : p.b = radix) (a : Fin 10 → ℝ) (he : (realCell p).mulVec a = 0) : a = 0 := by
  have hi := chamber_det p hu hv ht hb
  have h := (realCell p).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hi.ne')
  have hh := congrArg (fun b => (realCell p)⁻¹ *ᵥ b) he
  simp only [mulVec_mulVec,h,one_mulVec,mulVec_zero] at hh
  exact hh

#print axioms chamber_zero
end
end PlanarStar
