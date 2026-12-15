import ExteriorSieve.Mobius
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace ExteriorSieve
open Finset Function
open scoped Classical

variable {ι : Type} {s t : Finset ι} {f : Finset ι → ℝ} {i : ι}

variable [Fintype ι] {G : Finset ι → Prop}

abbrev Edge (ι : Type) := Finset ι × ι

def enlarged (e : Edge ι) := insert e.2 e.1

def boundary (G : Finset ι → Prop) (e : Edge ι) := G e.1 ∧ ¬G (enlarged e)

def charge (G : Finset ι → Prop) (s : Finset ι) :=
  ∑ e : Edge ι, if boundary G e ∧ enlarged e ⊆ s then (3:ℝ)^e.1.card else 0

def ticket (G : Finset ι → Prop) (s : Finset ι) (e : Edge ι) (t : Finset ι) :=
  if (boundary G e ∧ enlarged e ⊆ s) ∧ t ⊆ e.1 then (2:ℝ)^t.card else 0

lemma all_subsets (f : Finset ι → ℝ) (s : Finset ι) :
    (∑ t, if t ⊆ s then f t else 0) = ∑ t ∈ s.powerset, f t := by
  rw [←sum_filter]
  congr 1
  ext t
  simp

lemma charge_split :
    charge G s = ∑ t, ∑ e, ticket G s e t := by
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : boundary G e ∧ enlarged e ⊆ s
  · rw [if_pos h,←charges,←all_subsets]
    apply sum_congr rfl
    intro t _
    simp [ticket,h]
  · simp [ticket,h]

lemma charge_nonneg : 0 ≤ charge G s := by
  apply sum_nonneg
  intro i _
  split <;> positivity

lemma exit_le_charge (h : ¬G s) :
    (∑ t ∈ s.powerset, if G t then (2:ℝ)^t.card else 0) ≤ charge G s := by
  rw [charge_split, ←all_subsets]
  apply sum_le_sum
  intro t _
  have pos (e) (_ : e ∈ univ) : 0 ≤ ticket G s e t := by
    unfold ticket; split <;> positivity
  by_cases ht : t ⊆ s ∧ G t
  · obtain ⟨u,tu,us,gu,a,ah,b⟩ := first_exit h ht.2 ht.1
    let e : Edge ι := (u,a)
    have p : (boundary G e ∧ enlarged e ⊆ s) ∧ t ⊆ e.1 :=
      ⟨⟨⟨gu,b⟩,insert_subset ah us⟩,tu⟩
    rw [if_pos ht.1,if_pos ht.2]
    exact (if_pos p : ticket G s e t = _).symm.le.trans
      (single_le_sum pos (mem_univ e))
  · apply le_trans _ (sum_nonneg pos)
    split
    next hs => rw [if_neg (fun g => ht ⟨hs,g⟩)]
    next => rfl

lemma charge_one (h : ¬G s) (h0 : G ∅) : 1 ≤ charge G s := by
  apply le_trans _ (exit_le_charge h)
  have p : ∀ t ∈ s.powerset, 0 ≤ if G t then (2:ℝ)^t.card else 0 := by
    intro t _; split <;> positivity
  simpa [h0] using single_le_sum p (mem_powerset.mpr (empty_subset s))

lemma point_error (her : ∀ {u v}, u ⊆ v → G v → G u) (h0 : G ∅)
    (hf : ∀ t, |f t| ≤ 1) (s : Finset ι) :
    |f s - stop G f s| ≤ 2 * charge G s := by
  by_cases h : G s
  · rw [stop_exact (fun _ hh => her hh h),sub_self,abs_zero]
    exact mul_nonneg (by norm_num) charge_nonneg
  have hs : |stop G f s| ≤ charge G s := by
    unfold stop
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (exit_le_charge h)
    apply sum_le_sum
    intro i _
    split
    · exact delta_bound hf _
    · simp
  have le := (hf s).trans (charge_one h h0)
  exact (abs_sub _ _).trans ((add_le_add le hs).trans (two_mul _).symm.le)

end ExteriorSieve
end
