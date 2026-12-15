import NullWindow.Block
import FactorialThreshold.Binomial

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

lemma choose_upper {b : ℕ} (ha : a ≤ b) (i : ℕ) :
    b.choose (i+1) ≤ a.choose (i+1) + (b-a)*b.choose i := by
  induction b,ha using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Nat.choose_succ_succ,Nat.succ_sub hb,Nat.succ_mul]
    have h := Nat.choose_le_choose i (show b ≤ b+1 by omega)
    have h' := Nat.mul_le_mul_left (b-a) h
    rw [Nat.succ_eq_add_one i]
    omega

variable [FiniteDimensional K V] {s : Finset (Submodule K V)} {A : Submodule K V}

lemma from_inside (hs : uniform s r) (n : ℕ) (hn : finrank K V = n)
    (hA : finrank K A ≤ d) (k : ℕ) :
    (width (insert A s) - cod A) * (r-d).choose k + (cod A).choose (k+1) ≤
    volume (insert A s) (k+1) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : common (insert A ∅) = A := by simp [common]
    have he' : bands (insert A ∅) (k+1) = strip A (k+1) := by simp [bands]
    rw [width,volume,he,he',rank_strip,Nat.sub_self,zero_mul,zero_add]
  | @insert H t _ ih =>
    have hr := hs H (mem_insert_self ..)
    have hi := ih (fun _ hy => hs _ (mem_insert_of_mem hy))
    rw [insert_comm]
    let S := insert A t
    let j := cod (H ⊔ common S)
    have hspan : width (insert H S)+j = r+width S := by
      unfold width j
      rw [common_insert,cod_lattice,hr]
    have hs1 : cod A ≤ width S := cod_antitone (common_le (mem_insert_self ..))
    have hj : j ≤ r := hr ▸ cod_antitone le_sup_left
    have hj' : r-d ≤ j := by
      have h1 := cod_add A
      have h2 := cod_add (common (insert H S))
      change width (insert H S) + _ = _ at h2
      omega
    have hc := choose_difference hj k
    have hc' := Nat.mul_le_mul_left (r-j) (Nat.choose_le_choose k hj')
    have hp := price S H k
    rw [hr] at hp
    have de : width (insert H S) - cod A = width S - cod A + (r-j) := by omega
    change (width (insert H S) - cod A)*_ + _ ≤ volume (insert H S) _
    rw [de,add_mul]
    change (width S - cod A)*_ + _ ≤ volume S _ at hi
    change volume S _ + _ ≤ volume (insert H S) _ + j.choose (k+1) at hp
    omega

omit [FiniteDimensional K V] in
lemma rank_insert (hk : strip A k ≤ bands s k) :
    volume (insert A s) k = volume s k := by
  have he : bands (insert A s) k = strip A k ⊔ bands s k := Finset.iSup_insert A s _
  rw [volume,he,sup_eq_right.mpr hk]
  rfl

end NullWindow
end
