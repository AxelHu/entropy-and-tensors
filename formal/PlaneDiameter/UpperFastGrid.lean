import PlaneDiameter.UpperRowProof

/-! Reuse the same rational phase floors across a sector. The two
coordinates of the Taylor polynomial are accumulated together. -/

namespace PlaneDiameter.UpperFastGrid

open UpperTaylor UpperCoordinates UpperGridData UpperRowProof Finset
open scoped Nat

def digitAt (a : ℤ) (k : ℕ) : ℤ :=
  ((scale:ℤ) * (-1:ℤ)^(k/2) * a^k) / (termDen k:ℤ)

def phasePair (x : ℚ) : ℤ × ℤ :=
  let q := snap scale x
  (List.range 80).foldl (fun s k =>
    let d := digitAt q k
    if k%2=0 then (s.1+d,s.2) else (s.1,s.2+d)) (0,0)

private theorem pair_fold (a : ℤ) (ls : List ℕ) (r : ℤ × ℤ) :
    ls.foldl (fun (s:ℤ×ℤ) k =>
      if k%2=0 then (s.1+digitAt a k,s.2) else (s.1,s.2+digitAt a k)) r =
    (r.1+(ls.map (fun k => if k%2=0 then digitAt a k else 0)).sum,
     r.2+(ls.map (fun k => if k%2=0 then 0 else digitAt a k)).sum) := by
  induction ls generalizing r with
  | nil => simp
  | cons k xs ih =>
    by_cases h : k%2=0 <;> simp [h,ih,add_assoc]

private theorem sum_map_range_80 (f : ℕ → ℤ) :
    ((List.range 80).map f).sum = ∑ i ∈ Finset.range 80, f i := by
  have h := mapped_sum_fold f (List.range 80) 0
  rw [zero_add,← Array.toList_range,Array.foldl_toList,range_fold,Fin.sum_univ_eq_sum_range] at h
  exact h.symm

theorem phasePair_eq (x : ℚ) : phasePair x = (cosDigit x,sinDigit x) := by
  unfold phasePair cosDigit sinDigit
  rw [pair_fold]
  apply Prod.ext
  · simpa only [zero_add] using sum_map_range_80
      (fun k => if k%2=0 then digitAt (snap scale x) k else 0)
  · simpa only [zero_add] using sum_map_range_80
      (fun k => if k%2=0 then 0 else digitAt (snap scale x) k)

def phaseRat (x : ℚ) : ℚ×ℚ :=
  let p := phasePair x
  ((p.1:ℚ)/scale,(p.2:ℚ)/scale)

theorem phaseRat_eq (x : ℚ) : phaseRat x = (cosRat x,sinRat x) := by
  simp [phaseRat,phasePair_eq,cosRat,sinRat]

def fastGridCoords (n m : ℕ) (k : Fin 3 → ℕ) : Array (ℤ × ℤ) :=
  let b := betaSeed n
  let r := snapped (1/(2*(phaseRat b).1))
  ((List.finRange 3).flatMap fun j =>
    let c := phaseRat (angleSeed n m k j)
    ((List.range (innerParts n)).map fun i =>
      let p := phaseRat (innerAngleSeed n m k j i)
      (snap outputScale (p.1-r*c.1),snap outputScale (p.2-r*c.2))) ++
    ((List.range (outerParts n m (k j))).map fun i =>
      let p := phaseRat (outerAngleSeed n m k j i)
      (snap outputScale (r*p.1),snap outputScale (r*p.2)))).toArray

theorem fastGridCoords_eq (n m : ℕ) (k : Fin 3 → ℕ) :
    fastGridCoords n m k = gridCoords n m k := by
  simp only [gridCoords,fastGridCoords,upperLabels,List.map_flatMap,List.map_append,List.map_map]
  congr 2
  funext j
  simp [phaseRat_eq,coord,radiusRat,innerDigits,outerDigits,Function.comp_def]

end PlaneDiameter.UpperFastGrid
