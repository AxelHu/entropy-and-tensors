import DiagonalDimension.Superletters
import DiagonalDimension.AnchorCount
import DiagonalDimension.ExitPrice

/-! Natural-scale tests finish before the requested depth, while the full word passes it. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] {M h : ℕ}

variable {D} {L : ℕ}
variable (H : D.Ready M h) (hM : D.LongEnough L M) (n : ℕ)

def Ready.regular (L : ℕ) (n : ℕ) :=
  (D.group H.pos).typical (D.stage L M n) (D.cores (D.stage L M n)) (n*h)

def Ready.depth (_H : D.Ready M h) (L : ℕ) := (h:ℝ)*(L+1)

lemma Ready.positive : 0 < H.depth L := by
  have := H.pos
  unfold depth
  positivity

include H hM

lemma Ready.window (i : I) :
    duration (D.stage L M n) i * (D.group H.pos).chi i + n*h ≤ n*H.depth L := by
  rw [D.stage_duration L hM,D.group_chi,depth]
  linarith only [mul_le_mul_of_nonneg_left (D.exit_upper L i) (show 0 ≤ (n:ℝ)*h by positivity)]

lemma Ready.room_nn (i : I) :
    0 ≤ (D.group H.pos).room (D.cores (D.stage L M n)) (n*H.depth L) (n*h) i := by
  let S := D.stage L M n
  have e : duration (D.cores S) i ≤ duration S i := by
    refine Nat.cast_le.mpr (card_le_card ?_)
    exact fun j hj => mem_filter.mpr ⟨mem_univ _,D.core_sub (S j) (mem_filter.mp hj).2⟩
  have ht := mul_le_mul_of_nonneg_right e ((D.group H.pos).chi_pos i).le
  unfold room
  unfold S at ht
  linarith only [ht,H.window hM n i,show 0 ≤ (n:ℝ)*h by positivity]

lemma Ready.small {x : W (W A h) (n*M)} (hx : x ∈ H.regular L n) (i : I) :
    |(D.group H.pos).L x i| ≤ Real.exp (-(n*H.depth L)) := by
  rw [←Real.log_le_iff_le_exp ((D.group H.pos).Lpos x i)]
  have hw := whole_length hx i
  rw [D.group_chi,Nat.cast_mul] at hw
  unfold depth
  linarith only [hw, mul_le_mul_of_nonneg_left (hM i).2 (show 0 ≤ (n:ℝ)*h by positivity)]

end DIFS

end DiagonalDimension
