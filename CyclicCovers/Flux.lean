import CyclicCovers.Adjoint
import Mathlib.Tactic.LinearCombination

/-! Cancellation between distinct slots in the two recurrences. -/
namespace CyclicCovers
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {l a : Vec I} {i j : I} {m : ℕ} {f : Coef I} {k : ℤ}

def raiseTerm (l : Vec I) (f : Coef I) (i j : I) (a : Vec I) :=
  (l j - (a + dir i) j + 1) * f (a + dir i - dir j) * f a * rho l a

def lowerTerm (l : Vec I) (f : Coef I) (i j : I) (a : Vec I) :=
  (a j + 1) * f (a + dir j) * f (a + dir i) * rho l a

lemma raise_zero (h : Singlet l m f) (i : I) (a : Vec I) :
    ∑ j, raiseTerm l f i j a = 0 := by
  simp only [raiseTerm,← sum_mul]
  rw [show ∑ j, (l j - (a + dir i) j + 1) * f (a + dir i - dir j) = 0 from h.up_eq _]
  ring

lemma lower_zero (h : Singlet l m f) (i : I) (a : Vec I) :
    ∑ j, lowerTerm l f i j a = 0 := by
  simp only [lowerTerm,← sum_mul]
  rw [show ∑ j, (a j + 1) * f (a + dir j) = 0 from h.down_eq _]
  ring

lemma cancel_cross (h : Singlet l m f) (e : i ≠ j) (k : ℤ) :
    ∑ a ∈ slice l i k, lowerTerm l f i j a = ∑ a ∈ slice l i k, raiseTerm l f i j a := by
  apply translate (dir j)
  · intro b hb hn
    have hf : f (b + dir j) ≠ 0 := fun he => hn (by simp [lowerTerm,he])
    exact slice_iff.mpr ⟨h.support hf,by rw [Pi.add_apply,dir_ne e.symm,add_zero]; exact (slice_iff.mp hb).2⟩
  · intro b hb hn
    have hf : f (b + dir i - dir j) ≠ 0 := fun he => hn (by simp [raiseTerm,he])
    have hk := box_iff.mp (h.support hf) j
    rw [Pi.sub_apply,Pi.add_apply,dir_ne e,dir_eq] at hk
    refine slice_iff.mpr ⟨box_iff.mpr ?_,by rw [Pi.sub_apply,dir_ne e.symm,sub_zero]; exact (slice_iff.mp hb).2⟩
    intro t
    have hh := box_iff.mp (slice_iff.mp hb).1 t
    rw [Pi.sub_apply]
    by_cases ht : j = t
    · subst t; rw [dir_eq]; omega
    rw [dir_ne ht,sub_zero]; exact hh
  · intro b hb hc
    have ht := box_iff.mp (slice_iff.mp hb).1 j
    have hu := box_iff.mp (slice_iff.mp hc).1 j
    rw [Pi.add_apply,dir_eq] at hu
    have he := rho_step ht.1 (by omega : b j < l j)
    have hv : b + dir j + dir i - dir j = b + dir i := by
      rw [add_right_comm,add_sub_cancel_right]
    rw [lowerTerm,raiseTerm,hv,Pi.add_apply,Pi.add_apply,dir_eq,dir_ne e]
    linear_combination -(f (b+dir j) * f (b+dir i)) * he

lemma cancel_total (h : Singlet l m f) (i : I) (k : ℤ) :
    ∑ a ∈ slice l i k, lowerTerm l f i i a = ∑ a ∈ slice l i k, raiseTerm l f i i a := by
  let x := fun j => ∑ a ∈ slice l i k, lowerTerm l f i j a
  let y := fun j => ∑ a ∈ slice l i k, raiseTerm l f i j a
  have h₁ : ∑ j, x j = 0 := by
    unfold x; rw [sum_comm]; exact sum_eq_zero (fun a _ => lower_zero h i a)
  have h₂ : ∑ j, y j = 0 := by
    unfold y; rw [sum_comm]; exact sum_eq_zero (fun a _ => raise_zero h i a)
  have hh : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j :=
    sum_congr rfl fun j hj => cancel_cross h (Ne.symm (mem_erase.mp hj).1) k
  rw [← add_sum_erase _ _ (mem_univ i),hh] at h₁
  rw [← add_sum_erase _ _ (mem_univ i)] at h₂
  exact add_right_cancel (h₁.trans h₂.symm)

end CyclicCovers
