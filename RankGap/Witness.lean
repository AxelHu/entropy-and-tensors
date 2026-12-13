import RankGap.Functional
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # An explicit abelian obstruction on 64 equiprobable samples -/
namespace RankGap

open Point

abbrev Sample := ZMod 4 × ZMod 4 × ZMod 4
abbrev Letter := ZMod 4 × ZMod 4

/-- The last observer records a pair. Pad the seven scalar outputs by zeros. -/
def obs (i : Point) (x : Sample) : Letter :=
  let (a,b,c) := x
  match i with
  | A => (a,0)
  | B => (b,0)
  | C => (c,0)
  | D => (a+b,0)
  | E => (a+c,0)
  | F => (b+c,0)
  | G => (a+b+c,0)
  | H => (a-b,2*c)

lemma obs_add (i : Point) (x y : Sample) :
    obs i (x+y) = obs i x + obs i y := by
  cases i <;> simp [obs, mul_add] <;> abel

def observe (U : Finset Point) : Sample →+ (Point → Letter) where
  toFun x i := if i ∈ U then obs i x else 0
  map_zero' := by funext i; cases i <;> simp [obs]
  map_add' x y := by
    funext i
    by_cases hi : i ∈ U <;> simp [hi, obs_add]

/-- Entropy in bits: each joint observation is uniform on its image. -/
noncomputable def h4 : Profile := fun U =>
  Real.logb 2 (Nat.card (observe U).range)

private def count (U : Finset Point) : ℕ :=
  (Finset.univ.filter fun x : Sample => ∀ i ∈ U, obs i x = 0).card

private lemma ker_card (U : Finset Point) : Nat.card (observe U).ker = count U := by
  classical
  letI := Fintype.ofFinite (observe U).ker
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold count
  congr 1
  ext x
  simp [AddMonoidHom.mem_ker, funext_iff, observe]

private lemma rank_at (U : Finset Point) (k : ℕ)
    (hc : 2^k * count U = 64) : h4 U = (k : ℝ) := by
  have eq := (observe U).ker.index_mul_card
  rw [AddSubgroup.index_eq_card, Nat.card_congr
      (QuotientAddGroup.quotientKerEquivRange (observe U)).toEquiv,
      ker_card, show Nat.card Sample = 64 by
        simp [Sample, Nat.card_eq_fintype_card, ZMod.card]] at eq
  have pos : 0 < count U := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hc
    exact absurd hc (by decide)
  have dim := Nat.mul_right_cancel pos (eq.trans hc.symm)
  simp only [h4, dim, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]

set_option maxHeartbeats 2000000

/-- The 38 required kernel sizes are checked directly by the Lean kernel,
not via native evaluation. -/
theorem witness_gap : gap h4 = -1 := by
  have hA : h4 {A} = (2 : ℕ) := rank_at _ 2 (by decide +kernel)
  have hB : h4 {B} = (2 : ℕ) := rank_at _ 2 (by decide +kernel)
  have hC : h4 {C} = (2 : ℕ) := rank_at _ 2 (by decide +kernel)
  have hD : h4 {D} = (2 : ℕ) := rank_at _ 2 (by decide +kernel)
  have hF : h4 {F} = (2 : ℕ) := rank_at _ 2 (by decide +kernel)
  have hG : h4 {G} = (2 : ℕ) := rank_at _ 2 (by decide +kernel)
  have hH : h4 {H} = (3 : ℕ) := rank_at _ 3 (by decide +kernel)
  have hAB : h4 {A, B} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hAC : h4 {A, C} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hAF : h4 {A, F} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hAG : h4 {A, G} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hBC : h4 {B, C} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hBE : h4 {B, E} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hCD : h4 {C, D} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hCG : h4 {C, G} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hCH : h4 {C, H} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hDE : h4 {D, E} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hDH : h4 {D, H} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hGH : h4 {G, H} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hABC : h4 {A, B, C} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  have hABD : h4 {A, B, D} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hABH : h4 {A, B, H} = (5 : ℕ) := rank_at _ 5 (by decide +kernel)
  have hACE : h4 {A, C, E} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hACG : h4 {A, C, G} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  have hACH : h4 {A, C, H} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  have hADE : h4 {A, D, E} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  have hAFG : h4 {A, F, G} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hBCF : h4 {B, C, F} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hBCG : h4 {B, C, G} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  have hBEG : h4 {B, E, G} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hCDG : h4 {C, D, G} = (4 : ℕ) := rank_at _ 4 (by decide +kernel)
  have hDEF : h4 {D, E, F} = (5 : ℕ) := rank_at _ 5 (by decide +kernel)
  have hDEG : h4 {D, E, G} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  have hABCG : h4 {A, B, C, G} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  have hABCH : h4 {A, B, C, H} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  have hABDE : h4 {A, B, D, E} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  have hDEFH : h4 {D, E, F, H} = (5 : ℕ) := rank_at _ 5 (by decide +kernel)
  have hABCDG : h4 {A, B, C, D, G} = (6 : ℕ) := rank_at _ 6 (by decide +kernel)
  simp only [gap,
    hA, hB, hC, hD, hF, hG, hH, hAB,
    hAC, hAF, hAG, hBC, hBE, hCD, hCG, hCH,
    hDE, hDH, hGH, hABC, hABD, hABH, hACE, hACG,
    hACH, hADE, hAFG, hBCF, hBCG, hBEG, hCDG, hDEF,
    hDEG, hABCG, hABCH, hABDE, hDEFH, hABCDG]
  norm_num


/-- Erasing any one observer still gives 64 different words. -/
theorem redundant (i : Point) : h4 Finset.univ = h4 (Finset.univ.erase i) := by
  have hall : h4 Finset.univ = (6:ℕ) := rank_at _ 6 (by decide +kernel)
  rw [hall, eq_comm]
  cases i <;> apply rank_at <;> decide +kernel

end RankGap
