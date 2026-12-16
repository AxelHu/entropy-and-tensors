import SlopeClouds.Cantor
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def divisions (p : ℕ) := 2^(4*p)
def rows (p : ℕ) := 2^(2*p)

lemma divisions_eq (p : ℕ) : (divisions p:ℝ) = 4^(2*p) := by
  unfold divisions
  push_cast
  rw [show 4*p = 2*(2*p) by omega,pow_mul]
  norm_num

lemma rows_eq (p : ℕ) : (rows p:ℝ) = 4^p := by
  unfold rows
  push_cast
  rw [pow_mul]
  norm_num

def slope (p j : ℕ) := (j:ℝ) * q (2*p)
def addr (p j : ℕ) := 3*q p + q p * bead (4*p) j
def ordinate (p j i : ℕ) (t : ℝ) := addr p j + q (5*p) * dot (2*p) i t
def height (p j i : ℕ) (t : ℝ) :=
  q (5*p)*(((i:ℝ)+t)*q (2*p) - slope p j * dot (2*p) i t)
def graph (p j i : ℕ) (t : ℝ) : Plane := !₂[height p j i t,ordinate p j i t]

lemma graph_fst (p j i : ℕ) (t : ℝ) : graph p j i t 0 = height p j i t := rfl
lemma graph_snd (p j i : ℕ) (t : ℝ) : graph p j i t 1 = ordinate p j i t := rfl
lemma graph_continuous (p j i : ℕ) : Continuous (graph p j i) := by
  have h : Continuous (fun z => ![height p j i z,ordinate p j i z]) := by
    apply continuous_pi
    intro k
    fin_cases k
    · change Continuous (height p j i)
      unfold height dot
      fun_prop
    · change Continuous (ordinate p j i)
      unfold ordinate dot
      fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

lemma q_14 (p : ℕ) : q (5*p) = q p*q (4*p) := by rw [← q_add];congr 1;omega
lemma q_52 (p : ℕ) : q (7*p) = q (5*p)*q (2*p) := by rw [← q_add];congr 1;omega
lemma q_51 (p : ℕ) : q (6*p) = q (5*p)*q p := by rw [← q_add];congr 1;omega

variable {p j i : ℕ} {t : ℝ}

lemma slope_lt (hj : j < divisions p) : 0 ≤ slope p j ∧ slope p j < 1 := by
  have h : (j:ℝ) < 4^(2*p) := (Nat.cast_lt.mpr hj).trans_eq (divisions_eq _)
  have hq := q_pos (2*p)
  exact ⟨mul_nonneg (by positivity) hq.le,
    (mul_lt_mul_of_pos_right h hq).trans_eq (by rw [mul_comm,q_mul])⟩

lemma span_ordinate (p j i : ℕ) (t : ℝ) :
    ordinate p j i t = 3*q p + q p * dot (4*p) j (dot (2*p) i t) := by
  unfold ordinate addr dot
  rw [q_14]
  ring

lemma ordinate_C (hp : 0 < p) (hj : j < divisions p) (hi : i < rows p)
    (ht : t ∈ C) : ordinate p j i t ∈ C := by
  have hb : bead p 1 = 3*q p := by
    cases p with
    | zero => omega
    | succ p => simp [bead]
  rw [span_ordinate,← hb]
  exact dot_C (n:=p) (i:=1) (one_lt_pow₀ (by decide) hp.ne') (dot_C hj (dot_C hi ht))

lemma ordinate_bounds (p j i : ℕ) (ht : t ∈ C) :
    3*q p ≤ ordinate p j i t ∧ ordinate p j i t ≤ 4*q p := by
  have hm := dot_mem (4*p) j (dot_mem (2*p) i (C_mem ht))
  rw [span_ordinate]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (q_pos p).le hm.1)
  · linarith [mul_le_of_le_one_right (q_pos p).le hm.2]

lemma height_bound (hj : j < divisions p) (hi : i < rows p) (ht : t ∈ C) :
    |height p j i t| ≤ q (5*p) := by
  have hs := slope_lt hj
  have hd := dot_mem (2*p) i (C_mem ht)
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    (show i+1 ≤ rows p from hi)
  rw [Nat.cast_add,Nat.cast_one,rows_eq] at h
  have hh : ((i:ℝ)+t)*q (2*p) ≤ 1 := calc
    _ ≤ 4^p * q (2*p) :=
      mul_le_mul_of_nonneg_right (by linarith [(C_mem ht).2]) (q_pos _).le
    _ ≤ 4^p * q p := mul_le_mul_of_nonneg_left (q_anti (by omega)) (by positivity)
    _ = 1 := by rw [mul_comm,q_mul]
  have h0 := mul_nonneg (add_nonneg (Nat.cast_nonneg (α:=ℝ) i) (C_mem ht).1) (q_pos (2*p)).le
  rw [height,abs_mul,abs_of_pos (q_pos _)]
  apply mul_le_of_le_one_right (q_pos _).le
  rw [abs_le]
  constructor <;> linarith [mul_le_one₀ hs.2.le hd.1 hd.2, mul_nonneg hs.1 hd.1]

end SlopeClouds
