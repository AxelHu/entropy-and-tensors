import TriangleClouds

/-!
External statement. Only the proofs use the project namespace. Cover counts
are for closed Euclidean balls with arbitrary centres. The limits are taken
over all positive real scales and gap parameters respectively.
-/

noncomputable section
namespace FraserTriangle
open Metric Filter Topology

abbrev Space := EuclideanSpace ℝ (Fin 2)
abbrev Letter := Option Bool
def north : Space := !₂[0,1]

def maps (t : ℝ) : Letter → Space → Space
  | some false, x => t • x
  | some true, x => t • x + (1-t) • (!₂[1,0] : Space)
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

theorem root_exists : ∃! p : ℝ, 7 / 4 < p ∧ p < 9 / 5 ∧ p ^ 3 - 2*p - 2 = 0 :=
  TriangleClouds.cubic_root

theorem strict_gap (p : ℝ) (h : 7 / 4 < p ∧ p < 9 / 5 ∧ p ^ 3 - 2*p - 2 = 0) :
    let t := p⁻¹
    1/2 < t ∧ t < 2/3 ∧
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
      Real.log 3 / -Real.log t < 2 ∧
      quasiAssouad K = 2 ∧ upperBox K < quasiAssouad K ∧
      (∃ δ : ℝ, 0 < δ ∧ localRate K δ = 2) ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y • north ∈ K := by
  have e : maps p⁻¹ = TriangleClouds.F p⁻¹ := by
    funext i x
    cases i with
    | none => rfl
    | some j =>
      cases j with
      | false => simp [maps,TriangleClouds.F,TriangleClouds.digit]
      | true => rfl
  dsimp only
  rw [e]
  exact TriangleClouds.triangle_clouds p ⟨h.1,h.2.1,h.2.2⟩

#print axioms root_exists
#print axioms strict_gap

end FraserTriangle
