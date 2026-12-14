import CommutingGraph.Lifts

/-! Lift the obstruction from subgroup rows to arbitrary finite groups.
The four independent labels, in path order, are a, x, y, b. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

def path (G : Type*) [Group G] [Fintype G] : ℝ :=
  𝔼 x : G, 𝔼 y : G, 𝔼 a : G, 𝔼 b : G,
    if Commute a x ∧ Commute y x ∧ Commute b y then 1 else 0

variable [Fintype H]

namespace Rows

def mean (R : Rows H) : ℝ :=
  𝔼 x : H, 𝔼 y : H, 𝔼 a : H, 𝔼 b : H,
    if a ∈ R.C x ∧ y ∈ R.C x ∧ b ∈ R.C y then 1 else 0

lemma sum_tap (R : Rows H) (x y : H) :
    (∑ a : H, ∑ b : H, if a ∈ R.C x ∧ y ∈ R.C x ∧ b ∈ R.C y then (1:ℝ) else 0)
    = R.tap x y := by
  by_cases he : y ∈ R.C x
  · have h (a : H) :
        (∑ b : H, if a ∈ R.C x ∧ y ∈ R.C x ∧ b ∈ R.C y then (1:ℝ) else 0) =
        if a ∈ R.C x then (R.deg y:ℝ) else 0 := by
      by_cases ha : a ∈ R.C x
      · simp only [ha,he,true_and,if_true]
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
        exact congrArg Nat.cast (R.count_neighbors y)
      simp [ha]
    simp only [h]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,tap,if_pos he,Int.cast_mul,
      z,z,Int.cast_natCast,Int.cast_natCast]
    exact congrArg (fun b : ℕ => (b:ℝ) * R.deg y) (R.count_neighbors x)
  simp [he,tap]

lemma formula (R : Rows H) : R.mean = R.walk / (Fintype.card H:ℝ)^4 := by
  simp only [mean,Fintype.expect_eq_sum_div_card,div_eq_mul_inv,←Finset.sum_mul,R.sum_tap,
    walk,Int.cast_sum,←inv_pow]
  ring

end Rows

theorem Cover.compute {G : Type*} [Group G] [Fintype G] {π : G →* H} (E : Cover π) :
    path G = E.rows.walk / (Fintype.card H:ℝ)^4 := by
  rw [←Rows.formula]
  have h : ∀ x y, π y ∈ E.rows.C (π x) ↔ Commute y x := E.row_iff
  simp only [path,Rows.mean,←h,←push_mean E.surj]

theorem path_ne_eighth (G : Type*) [Group G] [Fintype G] : path G ≠ 1/8 := by
  let E := center_cover G
  letI := Fintype.ofFinite (G ⧸ center G)
  rw [E.compute,Ne,div_eq_div_iff (by positivity) (by norm_num),one_mul,mul_comm]
  intro h
  exact E.rows.obstruction (by exact_mod_cast h)

#print axioms path_ne_eighth

end CommutingGraph
