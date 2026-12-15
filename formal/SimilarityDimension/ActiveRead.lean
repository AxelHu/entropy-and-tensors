import SimilarityDimension.RunTiming
import SimilarityDimension.Quiet

/-! All full strict systems admit the required tests, including systems with positive rotation entropy. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {k : ℕ}

variable {D} {z : E} {η M : ℝ}

variable {g j l f : ℕ} {τ : ℝ} {x y u v : W A n} {V : Submodule ℝ E}

variable {d K : ℝ}

theorem recognizes_active (D : SIFS A E) (U : Hub D.K) (hs : D.Strict) (hf : D.Full) :
    D.Recognizes (active U.H) := by
  obtain ⟨K,τ,hk,hτ,hh⟩ := D.scan_eventually hs hf U.h_closed (D.active_stable U)
  obtain ⟨M,hM⟩ := eventually_atTop.1 hh
  refine ⟨τ,hτ,M,fun J ε he => ?_⟩
  let a := |J| *(log 4/4)+1
  have hp : J*(log 4/4) ≤ a := by
    unfold a
    exact (mul_le_mul_of_nonneg_right (le_abs_self J) (by linarith [octave_pos])).trans
      (le_add_of_nonneg_right zero_le_one)
  have ha : 0 < a := by have := octave_pos;unfold a;positivity
  obtain ⟨b,_,hm⟩ := D.mixing U (by positivity : 0 < 3*a) ha
  apply eventually_atTop.1
  filter_upwards [D.time_budget he b,horizon_limit.eventually hm,
    horizon_limit.eventually (exp_dominates (K*a)),horizon_limit.eventually (eventually_ge_atTop 0)]
    with n hn hmix ht hpos
  obtain ⟨i,hi,hg,hg'⟩ := hn
  refine ⟨i,mixTime (horizon n)+mixTime (horizon n)*b,hi,hg,fun T => ?_⟩
  refine schedule_runs (f:=mixTime (horizon n)) (k:=mixTime (horizon n)*b) hM hk.le hg'
    (mul_nonneg ha.le hpos) ?_ ?_ ?_ T
  · rw [mul_right_comm J]
    exact mul_le_mul_of_nonneg_right hp hpos
  · rw [←mul_assoc]
    exact ht.trans ((exp_le_exp.mpr (by linarith : horizon n/4 ≤ horizon n/2)).trans (Nat.le_ceil _))
  rwa [←mul_assoc]

theorem strict_general (D : SIFS A E) (hs : D.Strict) (hf : D.Full) :
    D.s = D.rate := by
  obtain ⟨U⟩ := hub_exists D.K_closed
  exact D.strict_equality (active U.H) hs hf (D.active_stable U) (D.recognizes_active U hs hf)
    (D.quiet_active U)

end SIFS

end SimilarityDimension
