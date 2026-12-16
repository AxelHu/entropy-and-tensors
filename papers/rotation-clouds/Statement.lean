import RotationClouds

/-!
External statement. Only the proofs use the project namespace. Cover counts
are for closed Euclidean balls with arbitrary centres. The limits are taken
over all positive real scales and gap parameters respectively.
-/

noncomputable section
namespace FraserQuestion
open Metric Filter Topology

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Letter := Option Bool
def north : Space := !₂[0,1,0]

def maps (t : ℝ) : Letter → Space → Space
  | some false, x => t • (!₂[(3*x 0 - 4*x 1)/5, (4*x 0 + 3*x 1)/5, x 2] : Space)
  | some true, x => t • (!₂[x 0, (3*x 1 - 4*x 2)/5, (4*x 1 + 3*x 2)/5] : Space)
  | none, x => t • x + (1-t) • north

def fixed (f : Letter → Space → Space) (K : Set Space) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ K = ⋃ i, f i '' K

def N (K : Set Space) (r : ℝ) := (externalCoveringNumber r.toNNReal K).toNat
def profile (K : Set Space) (r : ℝ) := Real.log (N K r) / -Real.log r
def upperBox (K : Set Space) := limsup (profile K) (𝓝[>] 0)

def localRate (K : Set Space) (δ : ℝ) := sInf {s : ℝ |
  0 ≤ s ∧ ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1 ∧
  ∀ x ∈ K, ∀ R r : ℝ, 0 < r → r ≤ R → r ≤ R^(1+δ) → R < ρ →
    (N (K ∩ closedBall x R) r : ℝ) ≤ C * (R/r)^s}

def quasiAssouad (K : Set Space) := sSup {s | ∃ δ : ℝ, 0 < δ ∧ localRate K δ = s}

theorem strict_gap (t : ℝ) (h : 0 < t) (h' : t ≤ 1/25) :
    (∀ i, Function.Bijective (maps t i)) ∧
    (∀ i x y, dist (maps t i x) (maps t i y) = t * dist x y) ∧
    Function.Injective (fun w : List Letter => fun x => w.foldr (maps t) x) ∧
    ∃ K : Set Space,
      (fixed (maps t) K ∧ ∀ L, fixed (maps t) L → L = K) ∧ 0 ∈ K ∧ north ∈ K ∧
      (∀ r : ℝ, 0 < r → 0 < externalCoveringNumber r.toNNReal K ∧
        externalCoveringNumber r.toNNReal K ≠ ⊤) ∧
      (∀ x R (r : ℝ), 0 < r → externalCoveringNumber r.toNNReal (K ∩ closedBall x R) ≠ ⊤) ∧
      Tendsto (profile K) (𝓝[>] 0) (𝓝 (upperBox K)) ∧
      Tendsto (localRate K) (𝓝[>] 0) (𝓝 (quasiAssouad K)) ∧
      upperBox K ≤ Real.log 3 / -Real.log t ∧
      Real.log 3 / -Real.log t < Real.log 2 / Real.log 5 ∧
      Real.log 2 / Real.log 5 ≤ quasiAssouad K ∧
      quasiAssouad K ≤ 3 ∧ upperBox K < quasiAssouad K := by
  have e : maps t = RotationClouds.F t := by
    funext i x
    cases i with
    | none => rfl
    | some j => cases j <;> rfl
  rw [e]
  exact RotationClouds.rotation_clouds t h h'

theorem arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < (1/(25:ℝ)^m) ∧ 1/(25:ℝ)^m ≤ 1/25 ∧
      Real.log 3 / -Real.log (1/(25:ℝ)^m) < ε :=
  RotationClouds.arbitrarily_small ε hε

#print axioms strict_gap
#print axioms arbitrarily_small

end FraserQuestion
