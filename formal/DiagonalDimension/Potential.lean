import DiagonalDimension.ShortLabel

/-! A variance score depending only on a block's colors, mesh and observed cell. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

variable (S : Finset I)

def chosen (ε : ℝ) (r : I → ℝ) (x : W A n) :=
  best (D.fiber x) (zoom ε r (D.P S (n:=n)))

def sampled (ε : ℝ) (r : I → ℝ) (x : W A n) :=
  post (D.fiber x) (D.chosen S ε r x) x

def score (ε : ℝ) (r : I → ℝ) (x : W A n) :=
  occupancy (D.fiber x) (zoom ε r (D.P S)) (D.chosen S ε r x) x

def potential (ε : ℝ) (r : I → ℝ) (n : ℕ) :=
  mean (D.law n) (D.score S ε r)

variable (ε : ℝ) (r : I → ℝ)

lemma score_eq (x : W A n) : D.score S ε r x =
    ∑ i, axisV (D.sampled S ε r x) (zoom ε r (D.P S)) i := rfl

lemma chosen_fits (x : W A n) : Fits (zoom ε r (D.P S)) (D.chosen S ε r x) :=
  best_fits _ _

lemma score_nn (x : W A n) : 0 ≤ D.score S ε r x := occupancy_nn _ _ _ _

lemma score_le (x : W A n) : D.score S ε r x ≤ (Fintype.card I:ℝ) :=
  occupancy_cap _ _ (D.chosen_fits S ε r x) (D.fiber_pos.mpr rfl)

lemma potential_nn (n : ℕ) : 0 ≤ D.potential S ε r n := mean_nn _ (D.score_nn S ε r)

lemma potential_le (n : ℕ) : D.potential S ε r n ≤ (Fintype.card I:ℝ) :=
  (mean_mono _ (D.score_le S ε r)).trans_eq (mean_const _ _)

lemma potential_eq (n : ℕ) :
    D.potential S ε r n = mean (D.law n) (fun x =>
      peak (D.fiber x) (zoom ε r (D.P S (n:=n)))) := by
  have h := disintegrate_on (D.law n) D.colors (fun x y =>
    occupancy (D.fiber x) (zoom ε r (D.P S)) (D.chosen S ε r x) y)
    (by intro x y e; simp only [chosen,fiber,post_eq _ _ e])
  exact h.symm.trans (mean_eq _ fun x _ =>
    occupancy_mean (D.fiber x) (zoom ε r (D.P S)) (D.chosen S ε r x))

variable {M : ℕ} (p : ScalePath I M)

def stake (n H : ℕ) := ∑ j ∈ range H, D.potential S ε (p.r j) n

lemma stake_eq (n H : ℕ) : D.stake S ε p n H =
    mean (D.law n) (fun x => (p.ladder (D.P S) ε).weight (D.fiber x) H) := by
  simp only [stake,potential_eq,Ladder.weight,mean_sum,ScalePath.ladder]

end DIFS

end DiagonalDimension
