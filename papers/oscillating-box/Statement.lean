import OscillatingBox

/-!
Independent check of all statements of Theorem 1.1. Only the last proof term
refers to the project. The product metric in the covering numbers is the maximum
metric; the two displayed contraction tests use squared Euclidean distances.
-/
noncomputable section
namespace SixMaps
open Metric Filter Topology
open scoped ENNReal

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ
abbrev Letter := (Bool × Bool) ⊕ Bool

def r : ℕ → ℕ
  | 0 => 4
  | j+1 => r j ^ 3

def tag : Letter → ℕ
  | .inl (i,j) => 2*i.toNat + j.toNat
  | .inr u => 4+u.toNat

def F (t : ℝ) : Letter → Plane → Plane
  | .inl (i,j), (x,y) => (x/4,(y+i.toNat + t*j.toNat)/2)
  | .inr u, (x,y) => ((x+u.toNat)/2,(x+u.toNat)/2 + (1/2:ℝ)^24 * (y-x))

def G (t : ℝ) (d : Letter) (x : Space) :=
  (F t d x.1,(x.2+tag d)*(1/2:ℝ)^80)

def sq (x y : Plane) := (x.1-y.1)^2 + (x.2-y.2)^2
def cubeSq (x y : Space) := sq x.1 y.1 + (x.2-y.2)^2

variable {E : Type} [MetricSpace E]

def fixed (f : Letter → E → E) (K : Set E) :=
  K.Nonempty ∧ IsCompact K ∧ K = ⋃ i, f i '' K

def sole (f : Letter → E → E) (K : Set E) :=
  fixed f K ∧ ∀ L, fixed f L → L = K

def finiteCounts (K : Set E) :=
  ∀ δ : ℝ, 0 < δ → 0 < externalCoveringNumber δ.toNNReal K ∧
    externalCoveringNumber δ.toNNReal K ≠ ⊤

def profile (K : Set E) (δ : ℝ) :=
  Real.log (externalCoveringNumber δ.toNNReal K).toNat / -Real.log δ

def lower (K : Set E) := liminf (profile K) (𝓝[>] 0)
def upper (K : Set E) := limsup (profile K) (𝓝[>] 0)
def price : ℝ := 1 + Real.log (8/7) / Real.log 2

theorem six_maps :
    ∃ t : ℝ, HasSum (fun j => (1/2:ℝ)^(r j)) t ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (∀ i, Function.Bijective (F t i)) ∧
      (∀ i x y, sq (F t i x) (F t i y) ≤ sq x y / 2) ∧
      (∀ i, Function.Bijective (G t i)) ∧
      (∀ i x y, cubeSq (G t i x) (G t i y) ≤ cubeSq x y / 2) ∧
      ∃ (K : Set Plane) (L : Set Space),
        sole (F t) K ∧ sole (G t) L ∧ Prod.fst '' L = K ∧
        Pairwise (fun i j => Disjoint (G t i '' L) (G t j '' L)) ∧
        finiteCounts K ∧ finiteCounts L ∧
        1 ≤ lower K ∧ lower K ≤ price ∧ price < 6/5 ∧ 4/3 ≤ upper K ∧
        lower L ≤ price + 3/80 ∧ lower L < 5/4 ∧ 4/3 ≤ upper L ∧
        (¬∃ d : ℝ, Tendsto (profile K) (𝓝[>] 0) (𝓝 d)) ∧
        (¬∃ d : ℝ, Tendsto (profile L) (𝓝[>] 0) (𝓝 d)) := by
  have he : r = OscillatingBox.exponent := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [r,OscillatingBox.exponent,ih]
  rw [he]
  exact OscillatingBox.witness

#print axioms six_maps
end SixMaps
