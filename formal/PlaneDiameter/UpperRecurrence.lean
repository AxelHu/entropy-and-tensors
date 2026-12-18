import PlaneDiameter.UpperFastGrid

/-! The Taylor rows can also be evaluated by the manuscript's sequential
integer recurrence. This avoids reconstructing a factorial and two large
powers at each term of a kernel-checked grid. -/

namespace PlaneDiameter.UpperRecurrence

open UpperTaylor UpperCoordinates UpperGridData UpperFastGrid
open scoped Nat
set_option maxRecDepth 4096

def termNumer (q : ℤ) (k : ℕ) : ℤ := (scale:ℤ)*(-1:ℤ)^(k/2)*q^k

def advanceDigit (q : ℤ) (k : ℕ) : ℤ := if k%2=0 then q else -q

private theorem numer_succ (q : ℤ) (k : ℕ) :
    termNumer q (k+1) = termNumer q k * advanceDigit q k := by
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · have hk : (k+1)/2=k/2 := by omega
    simp only [termNumer,advanceDigit,h,if_true,hk,pow_succ q k]
    ring
  · have hk : (k+1)/2=k/2+1 := by omega
    simp only [termNumer,advanceDigit,h,one_ne_zero,if_false,hk,pow_succ]
    ring

private theorem denom_succ (k : ℕ) : termDen (k+1) = termDen k*scale*(k+1) := by
  simp only [termDen,pow_succ,Nat.factorial_succ]
  ac_rfl

def statStep (q : ℤ) (s : (ℤ×ℤ)×ℤ×ℕ) (k : ℕ) : (ℤ×ℤ)×ℤ×ℕ :=
  let d := s.2.1/(s.2.2:ℤ)
  let u := if k%2=0 then (s.1.1+d,s.1.2) else (s.1.1,s.1.2+d)
  (u,s.2.1*advanceDigit q k,s.2.2*scale*(k+1))

private theorem stat_exact (q : ℤ) (n : ℕ) :
    (List.range n).foldl (statStep q) ((0,0),scale,1) =
    ((List.range n).foldl (fun (s : ℤ×ℤ) k =>
        if k%2=0 then (s.1+digitAt q k,s.2) else (s.1,s.2+digitAt q k)) (0,0),
      termNumer q n,termDen n) := by
  induction n with
  | zero => simp [termNumer,termDen]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,statStep,numer_succ,denom_succ]
    rfl

def phaseRec (x : ℚ) : ℤ×ℤ :=
  let q := snap scale x
  ((List.range 80).foldl (statStep q) ((0,0),scale,1)).1

theorem phaseRec_eq (x : ℚ) : phaseRec x = phasePair x := by
  simp only [phaseRec,phasePair,stat_exact]

def phaseRatRec (x : ℚ) : ℚ×ℚ :=
  let p := phaseRec x
  ((p.1:ℚ)/scale,(p.2:ℚ)/scale)

theorem phaseRatRec_eq (x : ℚ) : phaseRatRec x = phaseRat x := by
  simp [phaseRatRec,phaseRat,phaseRec_eq]

def fastGridRec (n m : ℕ) (k : Fin 3 → ℕ) : Array (ℤ × ℤ) :=
  let b := betaSeed n
  let r := snapped (1/(2*(phaseRatRec b).1))
  ((List.finRange 3).flatMap fun j =>
    let c := phaseRatRec (angleSeed n m k j)
    ((List.range (innerParts n)).map fun i =>
      let p := phaseRatRec (innerAngleSeed n m k j i)
      (snap outputScale (p.1-r*c.1),snap outputScale (p.2-r*c.2))) ++
    ((List.range (outerParts n m (k j))).map fun i =>
      let p := phaseRatRec (outerAngleSeed n m k j i)
      (snap outputScale (r*p.1),snap outputScale (r*p.2)))).toArray

theorem fastGridRec_eq (n m : ℕ) (k : Fin 3 → ℕ) :
    fastGridRec n m k = gridCoords n m k := by
  rw [← fastGridCoords_eq]
  simp [fastGridRec,fastGridCoords,phaseRatRec_eq]

end PlaneDiameter.UpperRecurrence
