import CommutingGraph.Rows

/-! Count homomorphisms of the four-vertex path by its middle edge. -/
noncomputable section
namespace CommutingGraph
open Set Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

namespace Rows
variable (R : Rows H) [Fintype H]

def z (x : H) : ℤ := R.deg x

def tap (x y : H) : ℤ := if y ∈ R.C x then R.z x * R.z y else 0

def walk : ℤ := ∑ x, ∑ y, R.tap x y

def gaps : ℤ := ∑ x ∈ bulk, ∑ y ∈ bulk,
  if y ∈ R.C x then (R.z x-R.z y)^2 else 0

omit [Fintype H] in
lemma tap_comm (x y : H) : R.tap x y = R.tap y x := by
  unfold tap; rw [R.symm_iff y x,mul_comm]

lemma tap_one (x : H) : R.tap x 1 = R.z x * Fintype.card H := by
  simp [tap,z,deg_one]

lemma gap_nonneg : 0 ≤ R.gaps := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split
  · exact sq_nonneg _
  · exact le_rfl

lemma strip_one (f : H → ℤ) : (∑ x, f x) = f 1 + ∑ x ∈ bulk, f x :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

lemma walk_split :
    R.walk = (Fintype.card H:ℤ)^2 +
      2 * ∑ x ∈ bulk, (R.z x * Fintype.card H) +
       ∑ x ∈ bulk, ∑ y ∈ bulk, R.tap x y := by
  rw [walk,strip_one,strip_one]
  have h : ∀ x, (∑ y, R.tap x y) = R.z x * Fintype.card H + ∑ y ∈ bulk, R.tap x y := by
    intro x; rw [strip_one,R.tap_one]
  have e : ∀ y, R.tap 1 y = R.z y * Fintype.card H := by
    intro y; rw [R.tap_comm,R.tap_one]
  simp only [h,e,Finset.sum_add_distrib]
  rw [show R.z 1 = (Fintype.card H:ℤ) by rw [z,deg_one]]
  ring

lemma row (x : H) :
    (∑ y ∈ bulk, if y ∈ R.C x then R.z x ^2 else 0) = (R.z x - 1)*R.z x^2 := by
  have h : (∑ y, if y ∈ R.C x then R.z x ^2 else 0) = R.z x * R.z x^2 := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact congrArg (fun b : ℕ => (b:ℤ) * R.z x^2) (R.count_neighbors x)
  rw [strip_one,if_pos (one_mem _)] at h
  linarith

lemma gap_identity : R.gaps =
    2*(∑ x ∈ bulk, (R.z x - 1)*R.z x^2) -
    2*(∑ x ∈ bulk, ∑ y ∈ bulk, R.tap x y) := by
  let f := fun x y => if y ∈ R.C x then R.z x ^ 2 else (0 : ℤ)
  have h : ∀ x y, (if y ∈ R.C x then (R.z x-R.z y)^2 else 0) =
      f x y + f y x - 2*R.tap x y := by
    intro x y;unfold f tap;rw [R.symm_iff x y]
    split <;> ring
  have e : (∑ x ∈ bulk, ∑ y ∈ bulk, f y x) = ∑ x ∈ bulk, ∑ y ∈ bulk, f x y :=
    Finset.sum_comm
  have a : ∀ x, (∑ y ∈ bulk, f x y) = (R.z x - 1) * R.z x^2 := R.row
  unfold gaps
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [e]
  simp only [a]
  ring

end Rows

end CommutingGraph
