import SlopeClouds.Direction

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def apt (v : ℝ) (p j : ℕ) :=
  v ∈ Set.Ioo (0:ℝ) 1 ∧ j < divisions p ∧ 0 ≤ v - slope p j ∧ v - slope p j ≤ q (2*p)

lemma select {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (p : ℕ) : ∃ j, apt v p j := by
  have hB : (0:ℝ) < divisions p := by rw [divisions_eq];positivity
  let w := v * (divisions p:ℝ)
  have he : w * q (2*p) = v := by
    unfold w
    rw [divisions_eq,mul_assoc,mul_comm ((4:ℝ)^(2*p)),q_mul,mul_one]
  have hl := Nat.floor_le (show 0 ≤ w from (mul_pos hv.1 hB).le)
  have hlt : w < (divisions p:ℝ) := mul_lt_of_lt_one_left hB hv.2
  refine ⟨⌊w⌋₊,hv,Nat.cast_lt.mp (hl.trans_lt hlt),?_,?_⟩
  · unfold slope
    linarith [mul_le_mul_of_nonneg_right hl (q_pos (2*p)).le]
  · unfold slope
    linarith [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one w) (q_pos (2*p))]

variable {v t s : ℝ} {p j i l : ℕ}

def center (v : ℝ) (p j : ℕ) := direction v (graph p j 0 0)
def pointAt (v : ℝ) (p j i : ℕ) (t : ℝ) := direction v (graph p j i t)

lemma center_mem (hp : 3 ≤ p) (hj : apt v p j) : center v p j ∈ imageAt v :=
  ⟨_, graph_mem (by omega : 0 < p) hj.2.1
    (by unfold rows;positivity : 0 < rows p) C_zero,rfl⟩

lemma reading (v : ℝ) (p j i : ℕ) (t : ℝ) :
    (pointAt v p j i t - center v p j)*denom v =
    ((i:ℝ)+t)*q (7*p) + (v-slope p j)*q (5*p)*dot (2*p) i t := by
  rw [pointAt,center,direction,direction,graph_fst,graph_snd,graph_fst,graph_snd,
    ← sub_div,div_mul_cancel₀ _ (denom_pos _).ne',height,height,ordinate,ordinate,q_52]
  simp [dot]
  ring

def number (p : ℕ) := 4^(p-3)
lemma number_eq (hp : 3 ≤ p) : (64:ℝ)*number p = 4^p := by
  have h : (4:ℝ)^(3:ℕ) = 64 := by norm_num
  unfold number
  push_cast
  rw [← h,← pow_add,Nat.add_sub_of_le hp]

lemma row_valid (hp : 3 ≤ p) (k : Fin (number p)) : 16*k.val < rows p := by
  have hh : (16:ℝ)*k.val < rows p := by
    rw [rows_eq,← number_eq hp]
    linarith [show (k.val:ℝ) < number p from Nat.cast_lt.mpr k.isLt,
      Nat.cast_nonneg (α:=ℝ) k.val]
  exact_mod_cast hh

lemma aspect (p : ℕ) : (4:ℝ)^p*q (7*p) = q (6*p) := by
  rw [show 7*p = p+6*p by omega,q_add,← mul_assoc,mul_comm ((4:ℝ)^p),q_mul,one_mul]

lemma packet_mem (hp : 3 ≤ p) (hj : apt v p j) (k : Fin (number p)) (ht : t ∈ C) :
    pointAt v p j (16*k.val) t ∈ imageAt v ∩ closedBall (center v p j) (q (6*p)) := by
  refine ⟨⟨_,graph_mem (by omega : 0 < p) hj.2.1 (row_valid hp k) ht,rfl⟩,?_⟩
  have h := dot_mem (2*p) (16*k.val) (C_mem ht)
  have h₀ : 0 ≤ (v-slope p j)*q (5*p)*dot (2*p) (16*k.val) t :=
    mul_nonneg (mul_nonneg hj.2.2.1 (q_pos _).le) h.1
  have h₁ : (v-slope p j)*q (5*p)*dot (2*p) (16*k.val) t ≤ q (7*p) := by
    refine (mul_le_of_le_one_right (mul_nonneg hj.2.2.1 (q_pos _).le) h.2).trans ?_
    rw [q_52,mul_comm (q _)]
    exact mul_le_mul_of_nonneg_right hj.2.2.2 (q_pos _).le
  have h₂ : (((16*k.val:ℕ):ℝ)+t+1)*q (7*p) ≤ q (6*p) := by
    refine le_trans ?_ (aspect p).le
    apply mul_le_mul_of_nonneg_right _ (q_pos _).le
    rw [← number_eq hp]
    push_cast
    linarith [show (k.val:ℝ)+1 ≤ number p by exact_mod_cast k.isLt,
      (C_mem ht).2,Nat.cast_nonneg (α:=ℝ) k.val]
  rw [mem_closedBall,Real.dist_eq,← mul_le_mul_iff_left₀ (denom_pos v),
    ← abs_of_pos (denom_pos v), ←abs_mul, reading]
  rw [abs_of_pos (denom_pos v)]
  have h₃ := mul_nonneg (add_nonneg (Nat.cast_nonneg (α:=ℝ) (16*k.val)) (C_mem ht).1)
    (q_pos (7*p)).le
  have h₄ := mul_le_mul_of_nonneg_left (denom_low v) (q_pos (6*p)).le
  apply abs_le.mpr
  constructor <;> linarith

lemma read_gap (v : ℝ) (p j i l : ℕ) (t s : ℝ) :
    |pointAt v p j i t - pointAt v p j l s| * denom v =
    |((i:ℝ)+t-l-s)*q (7*p)+(v-slope p j)*q (5*p)*
      (dot (2*p) i t - dot (2*p) l s)| := by
  nth_rw 1 [←abs_of_pos (denom_pos v)]
  rw [←abs_mul]
  congr 1
  linarith only [reading v p j i t,reading v p j l s]

end SlopeClouds
