import SimilaritySlices.Roll
import SimilaritySlices.HeavyKeys

/-! Block cylinders contract by their own total duration and act downstairs via the series key. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real MeasureTheory

theorem roll_dist (w : W (W A m) n) (x y : E) :
    dist (roll D.F w x) (roll D.F w y) = exp (-D.dur w) * dist x y := by
  induction n with
  | zero => simp [roll,dur]
  | succ n ih =>
    let v : W (W A m) n := fun j => w j.succ
    have he : w = prepend (w 0) v := by ext i; cases i using Fin.cases <;> simp [prepend,v]
    rw [he,roll_cons,roll_cons,dist_eq_norm,D.F_dist,←dist_eq_norm,ih,dur_cons,
      neg_add,Real.exp_add,D.exp_neg_ell,mul_assoc]

lemma roll_key {x y : W (W A m) n} (he : seriesKey D.F x = seriesKey D.F y) (z : E) :
    roll D.F x z = roll D.F y z := by
  have hi : ∀ u : W (W A m) n, roll D.F u z =
      (List.ofFn (seriesKey D.F u)).foldr (fun f a => f a) z := by
    intro u
    change (List.ofFn u).foldr D.F z = (List.ofFn ((D.F (n:=m)) ∘ u)).foldr _ _
    rw [←List.map_ofFn,List.foldr_map]
  rw [hi,he,← hi]

open Module Submodule
variable [FiniteDimensional ℝ E] (V : Submodule ℝ E) (h : D.Stable V)

lemma down_roll (w : W (W A m) n) (z : E) :
    roll (D.down V h).F w (out V z) = out V (roll D.F w z) := by
  unfold roll
  generalize List.ofFn w = v
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.foldr_cons,List.foldr_cons,ih,D.down_F V h]

lemma equal_preimages (x y : W (W A m) n) (S : Set Vᗮ)
    (he : seriesKey (D.down V h).F x = seriesKey (D.down V h).F y) :
    roll D.F x ⁻¹' (out V ⁻¹' S) = roll D.F y ⁻¹' (out V ⁻¹' S) := by
  ext z
  simp only [Set.mem_preimage,← D.down_roll V h,(D.down V h).roll_key he]

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
lemma F_meas (v : W A m) : Measurable (D.F v) := by
  unfold F
  exact (continuous_const.add (continuous_const.smul (D.O v).continuous)).measurable

lemma block_balance (m n : ℕ) : Balance D.measure (words (D.law m) n) (roll D.F) := by
  have he : roll D.letter (n:=m) = D.F := by
    funext w x
    exact D.act _ _
  have hh := D.letter_balance.rolls (fun a => (D.letter_continuous a).measurable) m
  rw [he] at hh
  exact hh.rolls (D.F_meas) n


end SIFS

end SimilarityDimension
