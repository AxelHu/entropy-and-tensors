import ExtremeBalls.Frame
import Mathlib.Data.Nat.Choose.Basic

/-! One random first element preserves the expected reciprocal-binomial weight of each set pair. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

def mass (a b : ℕ) : ℝ := 1 / ((a+b).choose b : ℝ)

lemma mass_nonneg (a b : ℕ) : 0 ≤ mass a b := by unfold mass; positivity

lemma mass_step (a b : ℕ) (ha : 0 < a) :
    a * mass (a-1) b = (a+b:ℝ)*mass a b := by
  cases a with
  | zero => exact (lt_irrefl _ ha).elim
  | succ a =>
    have h := Nat.choose_mul_succ_eq (a+b) b
    rw [show a+b+1=a.succ+b by omega,show a.succ+b-b=a.succ by omega] at h
    have he : (↑((a+b).choose b):ℝ) * (↑a.succ+b:ℝ) =
        (↑((a.succ+b).choose b):ℝ) * (↑a.succ:ℝ) := by exact_mod_cast h
    have hp : (0:ℝ) < (a+b).choose b := by exact_mod_cast Nat.choose_pos (by omega)
    have hq : (0:ℝ) < (a.succ+b).choose b := by exact_mod_cast Nat.choose_pos (by omega)
    rw [mass,mass,Nat.succ_sub_one]
    field_simp
    linarith

variable {V : Type} [DecidableEq V] {P Q X : Finset V}

lemma mass_split (hd : Disjoint P Q) (x : V) :
    (if x ∉ Q then mass #(P.erase x) #Q else 0) =
      (if x ∈ P then mass (#P-1) #Q else 0) +
      (mass #P #Q - if x ∈ P ∪ Q then mass #P #Q else 0) := by
  by_cases hp : x ∈ P
  · rw [if_pos (disjoint_left.mp hd hp),card_erase_of_mem hp]
    simp [hp]
  rw [erase_eq_of_notMem hp]
  by_cases hq : x ∈ Q <;> simp [hp,hq]

lemma mass_identity (hne : P.Nonempty) (hd : Disjoint P Q) (hp : P ⊆ X) (hq : Q ⊆ X) :
    (∑ x ∈ X, if x ∉ Q then mass #(P.erase x) #Q else 0) = #X * mass #P #Q := by
  have hy := union_subset hp hq
  simp_rw [mass_split hd]
  rw [sum_add_distrib,sum_sub_distrib,sum_ite_mem,sum_ite_mem,inter_eq_right.mpr hp,
    inter_eq_right.mpr hy,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    nsmul_eq_mul,mass_step _ _ (card_pos.mpr hne),card_union_of_disjoint hd]
  push_cast
  ring

end ExtremeBalls
