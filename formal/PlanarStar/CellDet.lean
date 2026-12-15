import PlanarStar.Elimination
import PlanarStar.Budget

/-! The same finite signed expansion controls the integer and real
determinants of the chamber matrix. -/
open Finset Matrix
namespace PlanarStar
set_option exponentiation.threshold 500
set_option maxHeartbeats 1100000

def intCell (p : Site) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => (atCell i j).val p.b (p.b^47) (p.b^1645)
noncomputable def realCell (p : Site) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j => (atCell i j).real p

private lemma signed (p : Site) (σ : Equiv.Perm (Fin 10)) :
    Expand p (2^356) (46,34,114)
      (((Equiv.Perm.sign σ:ℤˣ):ℤ) * ∏ i, intCell p (σ i) i)
      ((((Equiv.Perm.sign σ:ℤˣ):ℤ):ℝ) * ∏ i, realCell p (σ i) i) := by
  have h := Expand.prod univ (fun i => entry_expands p (σ i) i)
  rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_add_distrib,
    Equiv.sum_comp σ (fun i => (bRow i).1), Equiv.sum_comp σ (fun i => (bRow i).2),
    total_degrees, total_mass] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ
  · simp only [hσ,Units.val_one,Int.cast_one,one_mul]
    exact h
  · simp only [hσ,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one, neg_mul,one_mul]
    exact h.neg

theorem determinant_expands (p : Site) :
    Expand p (Nat.factorial 10*2^356) (46,34,114) (intCell p).det (realCell p).det := by
  have h := Expand.sum univ (signed p)
  rw [card_univ,Fintype.card_perm,Fintype.card_fin] at h
  rw [det_apply',det_apply']
  exact h

end PlanarStar
