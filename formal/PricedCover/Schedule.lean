import PricedCover.Endpoints

/-! Completion times of jobs with weight equal to duration. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable {J : Type} [Fintype J]

def workload (d key : J → ℕ) (t : ℕ) : ℕ :=
  ∑ j, if key j ≤ t then d j else 0

def finish (d key : J → ℕ) (j : J) : ℕ :=
  if d j = 0 then 0 else workload d key (key j)

def score (d a : J → ℕ) := ∑ j, d j * a j

def target (d : J → ℕ) := (∑ j, d j)^2 + ∑ j, (d j)^2

lemma workload_mono (d key : J → ℕ) {s t : ℕ} (h : s ≤ t) :
    workload d key s ≤ workload d key t := by
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

lemma workload_below (d key : J → ℕ) (j : J) :
    finish d key j ≤ workload d key (key j) := by
  unfold finish;split <;> omega

lemma workload_hits (d key : J → ℕ) (j : J) (h : d j ≠ 0) :
    finish d key j = workload d key (key j) := if_neg h

lemma target_expand [DecidableEq J] (d : J → ℕ) :
    target d = ∑ j, ∑ k, (d j * d k + if j = k then d j * d k else 0) := by
  simp only [target,sq,sum_add_distrib]
  simp [sum_mul,mul_sum]
  rw [sum_comm]

lemma double_expand (d key : J → ℕ) :
    2 * score d (finish d key) =
    ∑ j, ∑ k, (d j * (if key k ≤ key j then d k else 0) +
        d k * (if key j ≤ key k then d j else 0)) := by
  have e : score d (finish d key) =
      ∑ j, ∑ k, d j * (if key k ≤ key j then d k else 0) := by
    apply sum_congr rfl
    intro j _
    rw [←mul_sum]
    by_cases h : d j = 0
    · simp [h]
    rw [workload_hits d key _ h];rfl
  simp only [two_mul,e,sum_add_distrib]
  congr 1
  rw [sum_comm]

lemma target_le (d key : J → ℕ) : target d ≤ 2 * score d (finish d key) := by
  classical
  rw [target_expand,double_expand]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro k _
  by_cases h : j = k
  · simp [h]
  simp only [if_neg h]
  rcases le_total (key k) (key j) with a|a
  · rw [if_pos a,add_zero]; exact Nat.le_add_right _ _
  · rw [if_pos a,add_zero,mul_comm (d j) (d k)]
    exact Nat.le_add_left _ _

lemma target_eq (d : J → ℕ) {key : J → ℕ} (inj : Injective key) :
    2 * score d (finish d key) = target d := by
  classical
  rw [target_expand,double_expand]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  by_cases h : j = k
  · simp [h]
  rcases lt_or_gt_of_ne (mt (@inj j k) h) with e|e <;>
    simp [h,e.le,e.not_ge,mul_comm]

lemma workload_attained (d key priority : J → ℕ) (q : ℕ)
    (hne : ∃ j, key j ≤ q) :
    ∃ j, key j ≤ q ∧ workload d key q ≤ finish d priority j := by
  classical
  let D := univ.filter fun j => key j ≤ q ∧ d j ≠ 0
  by_cases h : D.Nonempty
  · obtain ⟨j,hj,mx⟩ := exists_max_image D priority h
    obtain ⟨le,nz⟩ := (mem_filter.mp hj).2
    refine ⟨j,le,?_⟩
    rw [workload_hits _ _ _ nz]
    apply sum_le_sum
    intro k _
    by_cases a : key k ≤ q ∧ d k ≠ 0
    · simp [a.1,mx k (mem_filter.mpr ⟨mem_univ _,a⟩)]
    by_cases b : key k ≤ q
    · simp [show d k = 0 by tauto]
    simp [b]
  obtain ⟨j,hj⟩ := hne
  refine ⟨j,hj,?_⟩
  have e : workload d key q = 0 := by
    apply sum_eq_zero
    intro k _
    split
    · exact Classical.byContradiction fun nk => h ⟨k,mem_filter.mpr
        ⟨mem_univ _,by constructor <;> assumption⟩⟩
    · rfl
  rw [e]; exact Nat.zero_le _

end
end PricedCover
