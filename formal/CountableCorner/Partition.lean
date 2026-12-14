import CountableCorner.Regular

/-! Disjointizing a countable family of principal ideals. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

namespace RegularOn
variable (h : RegularOn e)
include h

lemma partition (c : ℕ → R) :
    ∃ p : ℕ → R, Parcel p ∧ (∀ i, c i ∣ p i) ∧
      ∀ i, e * c i ∈ Ideal.span (Set.range p) := by
  choose b hb using fun i => h.div (c i)
  let u := fun i => c i * b i
  let d : ℕ → R := Nat.rec e (fun i v => v * (1-u i))
  let p := fun i => d i * u i
  have ds (i : ℕ) : d (i+1) = d i * (1-u i) := rfl
  have ep (i : ℕ) : d i * e = d i := by
    induction i with
    | zero => exact h.square
    | succ i ih => rw [ds,mul_right_comm,ih]
  have act (i : ℕ) : d i * u i * c i = d i * c i := by
    calc
      _ = d i * (u i * (e*c i)) := by rw [mul_left_comm (u i),←mul_assoc (d i) e,ep,mul_assoc (d i) (u i)]
      _ = d i * c i := by rw [show u i * (e*c i) = e*c i from (hb i).symm,←mul_assoc,ep]
  have v (i : ℕ) : d i * u i * u i = d i * u i := by
    change d i * u i * (c i*b i) = d i * (c i*b i)
    rw [←mul_assoc,act,mul_assoc]
  have dd (i : ℕ) : d i * d i = d i := by
    induction i with
    | zero => exact h.square
    | succ i ih =>
      rw [ds,mul_mul_mul_comm,ih,←mul_assoc,mul_sub,mul_one]
      have l : d i * (1-u i) * u i = 0 := by
        rw [mul_sub,mul_one,sub_mul,v,sub_self]
      rw [l,sub_zero]
  have dis (i j : ℕ) (k : i < j) : p i * d j = 0 := by
    induction j,k using Nat.le_induction with
    | base =>
      rw [ds,←mul_assoc,show p i * d i = p i by unfold p;rw [mul_right_comm,dd],
        mul_sub,mul_one,show p i * u i = p i from v i,sub_self]
    | succ j _ ih => rw [ds,←mul_assoc,ih,zero_mul]
  refine ⟨p,⟨fun i => by unfold p;rw [mul_mul_mul_comm,dd,←mul_assoc,v],?_⟩,
    fun i => dvd_mul_of_dvd_right (dvd_mul_right _ _) _,?_⟩
  · intro i j ij
    rcases lt_or_gt_of_ne ij with l|l
    · change p i * (d j * u j) = 0
      rw [←mul_assoc,dis i j l,zero_mul]
    rw [mul_comm]
    change p j * (d i * u i) = 0
    rw [←mul_assoc,dis j i l,zero_mul]
  intro i
  let J := Ideal.span (Set.range p)
  have q (n : ℕ) : e-d n ∈ J := by
    induction n with
    | zero => rw [show d 0 = e from rfl,sub_self];exact J.zero_mem
    | succ n ih =>
      rw [ds,mul_sub,mul_one,sub_sub_eq_add_sub,add_sub_right_comm]
      exact J.add_mem ih (Ideal.subset_span (Set.mem_range_self _))
  rw [show e * c i = (e - d i) * c i + p i * c i by unfold p;rw [act,sub_mul,sub_add_cancel]]
  exact J.add_mem (J.mul_mem_right _ (q i))
      (J.mul_mem_right _ (Ideal.subset_span (Set.mem_range_self _)))

end RegularOn
end
end CountableCorner
