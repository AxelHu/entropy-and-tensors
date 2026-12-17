import PlaneDiameter.ConicExact

/-! Exact charge witness. Only 72 weights are stored. No trigonometric values,
floating point, external oracle or numerical assumption enters the certificate. -/
namespace PlaneDiameter.Conic

def seed (k : ℕ) : Point :=
  let i : ℤ := k
  { x := 3*72^2 - 5*i^2 + 6*72*i
    y := 3*72^2 - i^2 - 6*72*i
    den := 2*(3*72^2+k^2) }

def rot (j : ℕ) (p : Point) : Point :=
  if j = 0 then p else
  if j = 1 then ⟨-p.x-3*p.y,p.x-p.y,2*p.den⟩ else
    ⟨-p.x+3*p.y,-p.x-p.y,2*p.den⟩

def node (i : ℕ) := rot (i/72) (seed (i%72))

def weights : Array ℕ := #[299469308262,230388680,317858941,369819479,406396587,434154134,456146734,474063425,488940422,501460058,512095498,521188148,528992222,535701929,541468837,546413382,550632756,554206443,557200210,559669031,561659275,563210368,564356061,565125430,565543654,565632633,565411488,564896956,564103718,563044657,561731077,560172873,558378677,556355966,554111158,551649681,548976023,546093772,543005634,539713444,536218154,532519817,528617544,524509458,520192616,515662920,510915002,505942072,500735740,495285793,489579912,483603331,477338396,470764026,463855015,456581143,448906023,440785578,432166014,422981065,413148169,402563055,391091856,378559255,364730011,349278786,331738022,311401036,287123330,256854606,216289337,154118529]

def wt (i : ℕ) : ℕ := weights[i%72]! - (if i=0 then 2 else 0)

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

def oneRow (i : ℕ) := sumN (fun j => wt j * lower (node i) (node j)) 216

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) :
    sumN f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Fin.sum_univ_castSucc,ih]; rfl
end PlaneDiameter.Conic
