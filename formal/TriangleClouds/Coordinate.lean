import TriangleClouds.Lower
import TriangleClouds.Words

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def flag (j : Fin 2) : Letter → Bool
  | none => decide (j = 1)
  | some b => decide (j = 0) && b

lemma digit_flag (j : Fin 2) (i : Letter) : digit i j = ibit (flag j i) := by
  fin_cases j <;> rcases i with _ | (_|_) <;> norm_num [flag,digit,north,ibit]

def coeff (p : ℝ) := (1-p⁻¹)*p
def sep (p : ℝ) := coeff p / cost p^2

variable {p : ℝ} (hp : Root p)
include hp

lemma Root.small : p⁻¹ < 2/3 := (inv_lt_iff_one_lt_mul₀ hp.pos).mpr (by linarith [hp.lo])
lemma Root.large : 1/2 < p⁻¹ := by
  rw [← one_div, lt_div_iff₀ hp.pos]; linarith [hp.hi]
lemma Root.lt : p⁻¹ < 1 := by linarith [hp.small]
lemma Root.invpos : 0 < p⁻¹ := inv_pos.mpr hp.pos
lemma Root.coeff_pos : 0 < coeff p := mul_pos (sub_pos.mpr hp.lt) hp.pos
lemma Root.sep_pos : 0 < sep p := div_pos hp.coeff_pos (sq_pos_of_pos hp.cost_pos)

lemma coordinate (j : Fin 2) (u : List Letter) :
    word p⁻¹ u 0 j = coeff p * (p⁻¹)^u.length * value p (u.map (flag j)).reverse := by
  induction u with
  | nil => simp [value]
  | cons i u ih =>
    rw [word_cons,F,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,
      digit_flag,ih,List.map_cons,List.reverse_cons,value_append,List.length_reverse,
      List.length_map,List.length_cons,pow_succ]
    simp only [value,mul_zero,zero_add]
    unfold coeff
    have h := hp.pos.ne'
    rw [inv_pow]
    field_simp

lemma coordinates_separated (j : Fin 2) {u v : List Letter}
    (hl : u.length = v.length) (hd : u.map (flag j) ≠ v.map (flag j)) :
    sep p * (2:ℝ)⁻¹^u.length ≤ |word p⁻¹ u 0 j - word p⁻¹ v 0 j| := by
  have h := value_lower hp (u := (u.map (flag j)).reverse)
    (v := (v.map (flag j)).reverse) (by simpa) (fun e => hd (by simpa using e))
  rw [List.length_reverse,List.length_map] at h
  rw [coordinate hp,coordinate hp,←hl,←mul_sub,abs_mul,
    abs_of_pos (mul_pos hp.coeff_pos (pow_pos hp.invpos _))]
  have e : (2:ℝ)⁻¹^u.length * (rad p ^ 2)^u.length = (p⁻¹)^u.length := by
    rw [←mul_pow]
    congr 1
    have hp0 := hp.pos.ne'
    field_simp
    linarith [hp.rad_mul]
  calc
    _ ≤ sep p * (2:ℝ)⁻¹^u.length *
        (|value p (u.map (flag j)).reverse - value p (v.map (flag j)).reverse| *
        (cost p ^ 2 * (rad p ^ 2) ^ u.length)) :=
      le_mul_of_one_le_right (mul_nonneg hp.sep_pos.le (by positivity)) h
    _ = _ := by
      rw [←e,sep]
      have h₁ := hp.cost_pos.ne'
      field_simp

end TriangleClouds
