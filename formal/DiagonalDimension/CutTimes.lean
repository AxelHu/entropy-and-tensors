import DiagonalDimension.RankFlow
import DiagonalDimension.Mask
import DiagonalDimension.Nested

/-! Integer exit times discretize the Lyapunov dimension before taking many blocks. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] [LinearOrder I]

variable (L : ℕ)

def exit (i : I) := ⌊(L:ℝ)/D.chi i⌋₊

def income := ∑ i, (D.exit L i:ℝ) * D.liftAt i

omit [LinearOrder I] [Fintype I] in
lemma exit_upper (i : I) : (D.exit L i:ℝ) * D.chi i ≤ L :=
  (le_div_iff₀ (D.chi_pos i)).mp (Nat.floor_le (div_nonneg (by positivity) (D.chi_pos i).le))

omit [LinearOrder I] [Fintype I] in
lemma exit_lower (i : I) : (L:ℝ) ≤ (D.exit L i:ℝ) * D.chi i + D.chi i := by
  have he : (L:ℝ)/D.chi i < (D.exit L i:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (D.chi_pos i),add_mul,one_mul] at he
  exact he.le

lemma income_upper : D.income L ≤ (L:ℝ)*D.dim := by
  unfold income dim
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_div_assoc,le_div_iff₀ (D.chi_pos i)]
  exact (mul_right_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_right (D.exit_upper L i) (D.liftAt_nn i))

lemma income_lower : (L:ℝ)*D.dim ≤ D.income L + ∑ i, D.liftAt i := by
  unfold income dim
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_div_assoc,div_le_iff₀ (D.chi_pos i)]
  exact (mul_le_mul_of_nonneg_right (D.exit_lower L i) (D.liftAt_nn i)).trans_eq (by ring)

def stage (M n : ℕ) : Mask I (n*M) := countdown fun i => n * D.exit L i

def LongEnough (M : ℕ) := ∀ i, D.exit L i ≤ M ∧ (L:ℝ) + 2 ≤ (M:ℝ)*D.chi i

omit [LinearOrder I] in
lemma long_enough : ∃ M, 0 < M ∧ D.LongEnough L M := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => ((L:ℝ)+2)/D.chi i)).bddAbove
  obtain ⟨M,hM⟩ := exists_nat_gt b
  refine ⟨M+1, Nat.succ_pos _,fun i => ?_⟩
  have he : (L:ℝ)+2 ≤ ((M+1:ℕ):ℝ)*D.chi i := by
    rw [←div_le_iff₀ (D.chi_pos i)]
    refine (show ((L:ℝ)+2)/D.chi i ≤ b from hb (Set.mem_range_self _)).trans ?_
    push_cast
    linarith
  exact ⟨Nat.cast_le (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ (D.chi_pos i)).mp
    ((D.exit_upper L i).trans (by linarith))),he⟩

omit [LinearOrder I] in
lemma stage_duration {M : ℕ} (hM : D.LongEnough L M) (n : ℕ) (i : I) :
    duration (D.stage L M n) i = (n:ℝ)*D.exit L i := by
  rw [stage,countdown_duration (fun k => n * D.exit L k) i (Nat.mul_le_mul_left n (hM i).1),Nat.cast_mul]

lemma stage_flow (hm : Monotone D.chi) {M : ℕ} (hM : D.LongEnough L M) (n : ℕ) :
    ∑ j, D.s (D.stage L M n j) = (n:ℝ) * D.income L := by
  have he (j : Fin (n*M)) : D.s (D.stage L M n j) = ∑ i ∈ D.stage L M n j, D.liftAt i := by
    symm
    apply D.telescope
    intro i hi k hk
    have hr : D.exit L i ≤ D.exit L k := Nat.floor_mono
      (div_le_div_of_nonneg_left (by positivity) (D.chi_pos k) (hm hk))
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (Nat.mul_le_mul_left n hr)⟩
  simp_rw [he]
  rw [mask_sum,income,mul_sum]
  exact sum_congr rfl fun i _ => by rw [stage_duration _ _ hM, mul_assoc]

end DIFS

end DiagonalDimension
