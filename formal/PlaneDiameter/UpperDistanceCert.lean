import PlaneDiameter.UpperFastProof

/-! A certificate entry supplies an integer square root as a proposal.
The kernel checks it with two integer comparisons, rather than rerunning
the root-finding algorithm for every matrix entry. -/

namespace PlaneDiameter.UpperDistanceCert

open UpperDistance UpperRowCheck UpperFastCheck UpperFastProof UpperRowProof

abbrev Coord := ℤ × ℤ
abbrev SignedCoord := Coord × ℤ

def sqrtOK (q d : ℕ) : Bool := decide (d*d ≤ q ∧ q < (d+1)*(d+1))

theorem sqrtOK_exact {q d : ℕ} (h : sqrtOK q d = true) : d = q.sqrt :=
  Nat.eq_sqrt.mpr (of_decide_eq_true h)

def certRow (u : Coord) : List SignedCoord → List ℕ → Option ℤ
  | [], [] => some 0
  | p::ps, d::ds =>
      if sqrtOK (pointSq u p.1) d then
        (certRow u ps ds).map (fun r => p.2*(d:ℤ)+r)
      else none
  | _, _ => none

theorem certRow_sound (u : Coord) (pz : List SignedCoord) {ds : List ℕ} {v : ℤ}
    (h : certRow u pz ds = some v) : v = fastRow pz u := by
  unfold fastRow
  rw [mapped_sum_fold,zero_add]
  induction pz generalizing ds v with
  | nil =>
    cases ds <;> simp_all [certRow]
  | cons p ps ih =>
    cases ds with
    | nil => simp [certRow] at h
    | cons d ds =>
      by_cases hd : sqrtOK (pointSq u p.1) d = true
      · cases hr : certRow u ps ds with
        | none => simp [certRow,hd,hr] at h
        | some r =>
          simp [certRow,hd,hr] at h
          rw [← h,sqrtOK_exact hd,ih hr]
          rfl
      · have hfalse : sqrtOK (pointSq u p.1) d = false :=
          Bool.eq_false_of_not_eq_true hd
        simp [certRow,hfalse] at h

def certRows (pz : List SignedCoord) : List Coord → List (List ℕ) → Option (List ℤ)
  | [], [] => some []
  | u::us, d::ds => do
    let r ← certRow u pz d
    let rs ← certRows pz us ds
    return r::rs
  | _, _ => none

theorem certRows_sound (pz : List SignedCoord) (p : List Coord)
    {ds : List (List ℕ)} {r : List ℤ}
    (h : certRows pz p ds = some r) : r = p.map (fastRow pz) := by
  induction p generalizing ds r with
  | nil => cases ds <;> simp_all [certRows]
  | cons u us ih =>
    cases ds with
    | nil => simp [certRows] at h
    | cons d ds =>
      cases h₁ : certRow u pz d with
      | none => simp [certRows,h₁] at h
      | some v =>
        cases h₂ : certRows pz us ds with
        | none => simp [certRows,h₁,h₂] at h
        | some rs =>
          simp [certRows,h₁,h₂] at h
          rw [← h,certRow_sound u pz h₁,ih h₂]
          rfl

def certCheck (n : ℕ) (p : Array Coord) (z : Array ℤ) (ds : List (List ℕ)) : Bool :=
  match certRows (p.toList.zip z.toList) p.toList ds with
  | none => false
  | some r => upperCheckGivenRows n p.size z r.toArray

theorem certCheck_sound {n : ℕ} {p : Array Coord} {z : Array ℤ} {ds : List (List ℕ)}
    (h : certCheck n p z ds = true) : upperCheck n p z = true := by
  cases hR : certRows (p.toList.zip z.toList) p.toList ds with
  | none => simp [certCheck,hR] at h
  | some r =>
    have eq := certRows_sound _ _ hR
    rw [← check_eq]
    unfold fastCheck fastRows
    simpa only [certCheck,hR,eq] using h

end PlaneDiameter.UpperDistanceCert
