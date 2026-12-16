import TriangleClouds.Coordinate

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma eq_of_flags {u v : List Letter} (h : ∀ j, u.map (flag j) = v.map (flag j)) : u = v := by
  induction u generalizing v with
  | nil =>
    have e := h 0
    simpa using e.symm
  | cons i u ih =>
    cases v with
    | nil => simpa using h 0
    | cons j v =>
      simp only [List.map_cons,List.cons.injEq] at h
      have e : i = j := by
        have e₀ := (h 0).1
        have e₁ := (h 1).1
        rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> simp_all [flag]
      rw [e,ih (fun a => (h a).2)]

variable {p : ℝ} (hp : Root p)
include hp

lemma free : Function.Injective (word p⁻¹) := by
  intro u v h
  have hl : u.length = v.length := by
    have e := word_dist hp.invpos u north 0
    rw [h,word_dist hp.invpos,north_dist,mul_one,mul_one] at e
    exact (pow_right_strictAnti₀ hp.invpos hp.lt).injective e.symm
  apply eq_of_flags
  intro j
  by_contra hd
  have e := coordinates_separated hp j hl hd
  rw [h,sub_self,abs_zero] at e
  exact (not_le.mpr (mul_pos hp.sep_pos (by positivity))) e

end TriangleClouds
