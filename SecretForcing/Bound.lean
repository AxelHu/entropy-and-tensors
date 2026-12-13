import SecretForcing.Joint

/-! # A forced violation on thirty participants -/
namespace SecretForcing.Thirty
open RankGap RankGap.Point
universe u v
variable {r : Rank Label} {δ : ℝ}

private lemma upper (a : Fit r δ) (U : Finset Point) (n : ℕ) (hn : size U = n) :
    projected r U ≤ h4 U + 8 * n * δ := hn ▸ (joint a U).2

private lemma lower (a : Fit r δ) (U : Finset Point) (n : ℕ) (hn : size U = n) :
    h4 U - 2 * n * δ ≤ projected r U := hn ▸ (joint a U).1

set_option maxHeartbeats 2000000 in
theorem defect (a : Fit r δ) : gap (projected r) ≤ -1 + 750 * δ := by
  have ideal := witness_gap
  have hA := upper a {A} 1 (by decide)
  have hB := upper a {B} 1 (by decide)
  have hC := upper a {C} 1 (by decide)
  have hF := upper a {F} 1 (by decide)
  have hG := upper a {G} 1 (by decide)
  have hAC := upper a {A,C} 2 (by decide)
  have hBC := upper a {B,C} 2 (by decide)
  have hCH := upper a {C,H} 3 (by decide)
  have hDE := upper a {D,E} 2 (by decide)
  have hGH := upper a {G,H} 3 (by decide)
  have hABD := upper a {A,B,D} 3 (by decide)
  have hABH := upper a {A,B,H} 4 (by decide)
  have hACE := upper a {A,C,E} 3 (by decide)
  have hAFG := upper a {A,F,G} 3 (by decide)
  have hBCF := upper a {B,C,F} 3 (by decide)
  have hBEG := upper a {B,E,G} 3 (by decide)
  have hCDG := upper a {C,D,G} 3 (by decide)
  have hABCG := upper a {A,B,C,G} 4 (by decide)
  have hABCH := upper a {A,B,C,H} 5 (by decide)
  have hDEFH := upper a {D,E,F,H} 5 (by decide)
  have hD := lower a {D} 1 (by decide)
  have hH := lower a {H} 2 (by decide)
  have hAB := lower a {A,B} 2 (by decide)
  have hAF := lower a {A,F} 2 (by decide)
  have hAG := lower a {A,G} 2 (by decide)
  have hBE := lower a {B,E} 2 (by decide)
  have hCD := lower a {C,D} 2 (by decide)
  have hCG := lower a {C,G} 2 (by decide)
  have hDH := lower a {D,H} 3 (by decide)
  have hABC := lower a {A,B,C} 3 (by decide)
  have hACG := lower a {A,C,G} 3 (by decide)
  have hACH := lower a {A,C,H} 4 (by decide)
  have hADE := lower a {A,D,E} 3 (by decide)
  have hBCG := lower a {B,C,G} 3 (by decide)
  have hDEF := lower a {D,E,F} 3 (by decide)
  have hDEG := lower a {D,E,G} 3 (by decide)
  have hABDE := lower a {A,B,D,E} 4 (by decide)
  have hABCDG := lower a {A,B,C,D,G} 5 (by decide)
  simp only [gap,Nat.cast_ofNat,Nat.cast_one] at *
  linarith

theorem separation (a : Fit r δ) (hm : projected r ∈ mixedCone.{u,v}) :
    1 ≤ 750 * δ := by
  linarith only [closed_nonneg hm, defect a]

theorem exactly_forced (a : Fit r 0) : projected r = h4 := by
  funext U
  have e := joint a U
  exact le_antisymm (by simpa using e.2) (by simpa using e.1)

end SecretForcing.Thirty
