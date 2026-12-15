import NullWindow.Mixed
import FactorialThreshold.Binomial

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

lemma rect (b e f k : ℕ) :
    (b+e).choose (k+2) + (b+f).choose (k+2) + e*f*b.choose k ≤
    (b+f+e).choose (k+2)+ b.choose (k+2) := by
  induction e with
  | zero => simp [add_comm]
  | succ e ih =>
    have h0 := choose_difference (show b+e ≤ b+f+e by omega) k
    rw [show b+f+e-(b+e)=f by omega] at h0
    have h1 := Nat.mul_le_mul_left f (Nat.choose_le_choose k (show b ≤ b+e by omega))
    rw [←add_assoc,←add_assoc (b+f),Nat.choose_succ_succ,Nat.choose_succ_succ
      (b+f+e) (k+1), Nat.succ_mul,add_mul]
    simp only [Nat.succ_eq_add_one, show k+1+1=k+2 by omega] at *
    omega

variable [FiniteDimensional K W] {E F : Submodule K W}

lemma rectangle_loss (hEF : Disjoint E F) (k : ℕ) :
    finrank K ↥(strip E (k+2) ⊔ strip F (k+2) : Submodule K (Alt K W (k+2))) +
    finrank K E * finrank K F * (cod (E ⊔ F)).choose k ≤
    finrank K (Alt K W (k+2)) := by
  have h := (strip E (k+2)).finrank_sup_add_finrank_inf_eq (strip F (k+2))
  rw [strip_cap E F (k+1),rank_strip,rank_strip,rank_strip] at h
  have h1 := cod_lattice E F
  rw [hEF.eq_bot] at h1
  have h2 := cod_add (⊥ : Submodule K W)
  simp at h2
  have h3 := cod_add E
  have h4 := cod_add F
  have hr := rect (cod (E ⊔ F)) (finrank K E) (finrank K F) k
  rw [show cod (E ⊔ F)+finrank K E = cod F by omega,
    show cod (E ⊔ F)+finrank K F = cod E by omega,h3] at hr
  rw [rank_alt]
  omega

end NullWindow
end
