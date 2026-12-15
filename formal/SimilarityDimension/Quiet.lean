import SimilarityDimension.ShortFactors
import SimilarityDimension.Still

/-! The orthogonal complement of the active directions carries only logarithmic rotation entropy. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open scoped commutatorElement
open Metric Filter Topology


variable (U : Hub D.K)

omit [FiniteDimensional ℝ E] in
lemma active_stable : D.Stable (active U.H) :=
  fun _ x => U.h_normal.active_turn (D.O_mem x)

lemma quiet_active : D.Quiet (active U.H) := by
  obtain ⟨a,ha,hc⟩ := U.commute_side
  obtain ⟨R,hr,f,hf,he⟩ := D.short_factors ha
  letI := hr.fintype
  letI : Nonempty R := ⟨(he []).choose⟩
  apply D.quiet_of_side
  intro ε hε
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (Real.log (Fintype.card R)/(ε/2)))
  filter_upwards [hs,log_small (Fintype.card (A × R)) (half_pos hε)] with n hn hl
  choose p w hw hx using fun x : W A n => he (List.ofFn x)
  let cnt (x : W A n) (i : A × R) : Fin (n+1) :=
    ⟨(w x).count i, Nat.lt_succ_of_le (List.count_le_length.trans (by simp [hw]))⟩
  have hi : (D.law n).H (D.sideRot (active U.H)) ≤
      (D.law n).H (fun x => (p x, cnt x)) := by
    refine (D.law n).H_mono _ _ ?_
    intro x y h
    have hp : p x = p y := congrArg Prod.fst h
    have ht : List.Perm (w x) (w y) := by
      refine List.perm_iff_count.mpr fun i => ?_
      exact congrArg (fun t => (t.2 i).val) h
    funext z
    rw [sideRot,sideRot,turn_shadow,D.active_stable U n,turn_shadow,D.active_stable U n]
    have hz : shadow (active U.H) z ∈ silent U.H := by
      unfold shadow active
      exact (Submodule.orthogonal_orthogonal (silent U.H)).le
        (((silent U.H)ᗮ)ᗮ.starProjection_apply_mem _)
    rw [O,O,hx,hx,hp,mul_apply,mul_apply]
    exact congrArg (p y).val (U.side_perm f (fun i => (hf i).1)
      (fun i j => hc _ (hf i).1 (hf i).2 _ (hf j).1 (hf j).2) ht _ hz)
  refine hi.trans ((H_pair_le (D.law n) p cnt).trans
    ((add_le_add ((D.law n).H_bound p) ((D.law n).H_bound cnt)).trans ?_))
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow]
  linarith only [hl,(div_le_iff₀ (half_pos hε)).mp hn]

end SIFS

end SimilarityDimension
