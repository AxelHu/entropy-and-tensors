import ParabolicLayers

/-!
Independent statement check. All objects in the statements below are defined
from Lean and Mathlib, with none from the library. The only proof terms are
references to the corresponding theorems, checked by definitional equality.
-/
noncomputable section
namespace CheckParabolicLayers
open MeasureTheory Metric Filter Topology
open scoped Classical

abbrev Letter := Bool × Bool × Bool
abbrev V := ℝ × ℝ

def bit (b : Bool) : ℝ := if b then 1 else 0
def u (d : Letter) : ℝ := (bit d.1 + Real.sqrt 2 * bit d.2.1)/10
def F (d : Letter) (p : V) : V :=
  (p.1/2 + u d, p.2/4 + u d * p.1 + (u d)^2 + bit d.2.2/10)
def A (d : Letter) (p : V) : V := (p.1/2, p.2/4 + u d * p.1)
def len (p : V) := Real.sqrt (p.1^2 + p.2^2)
def stretch (w : List Letter) : Set ℝ :=
  {r | ∃ p : V, len p = 1 ∧ r = len (w.foldr A p)}
def H : ℝ := -∑ _ : Letter, (1/8:ℝ) * Real.log (1/8)
def capped : ℝ :=
  min 2 (if H ≤ Real.log 2 then H / Real.log 2
         else 1 + (H - Real.log 2)/Real.log 4)

-- 'V' here has the product (sup) metric. The second local assertion below
-- additionally checks Euclidean disk masses. All logarithms are natural.
def exactDimension {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (ν : Measure E) (d : ℝ) : Prop :=
  (∀ᵐ x ∂ν, Tendsto (fun r => Real.log (ν.real (ball x r)) / Real.log r)
    (𝓝[>] 0) (𝓝 d)) ∧
  (∀ S : Set E, ν S ≠ 0 → ENNReal.ofReal d ≤ dimH S) ∧
    ∃ S : Set E, MeasurableSet S ∧ ν Sᶜ = 0 ∧ dimH S = ENNReal.ofReal d

theorem example_check :
    (∀ d, Function.Bijective (F d)) ∧
    (∀ d x y, ((F d x).1-(F d y).1)^2 + ((F d x).2-(F d y).2)^2
      ≤ (1/2 : ℝ)*((x.1-y.1)^2+(x.2-y.2)^2)) ∧
    (∃ d e x, A d (A e x) ≠ A e (A d x)) ∧
    (∀ x : V, (∀ d, ∃ c : ℝ, A d x = c • x) → x.1 = 0) ∧
    (∀ n (w w' : Fin n → Letter), w ≠ w' → ∀ x, (1/60:ℝ)^n ≤
      dist ((List.ofFn w).foldr F x) ((List.ofFn w').foldr F x)) ∧
    (∀ w : ℕ → List Letter, (∀ n, (w n).length = n) →
      Tendsto (fun n : ℕ => Real.log (sSup (stretch (w n))) / n) atTop (𝓝 (-Real.log 2)) ∧
      Tendsto (fun n : ℕ => Real.log (sInf (stretch (w n))) / n) atTop (𝓝 (-Real.log 4)) ∧
      ∀ n, (w n).foldr A (0,1) = (0,1/4^n)) ∧
    (0 < Real.log 2 ∧ Real.log 2 < Real.log 4 ∧
      H = Real.log 2 + Real.log 4 ∧ capped = 2) ∧
    ∃ ν : Measure V, IsProbabilityMeasure ν ∧
      ν = Measure.sum (fun d => ENNReal.ofReal (1/8) • ν.map (F d)) ∧
      (∀ a b c d e f : ℝ, (∀ᵐ x ∂ν,
          a*x.1^2 + b*x.1*x.2 + c*x.2^2 + d*x.1 + e*x.2 + f = 0) →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∧
      exactDimension (ν.map Prod.fst) 1 ∧ exactDimension ν (3/2) ∧
      (∀ᵐ x ∂ν, Tendsto (fun r => Real.log (ν.real {y | len (y-x) < r}) / Real.log r)
        (𝓝[>] 0) (𝓝 (3/2))) ∧
      min (1:ℝ) (3/2) = 1 ∧ 3/2 < capped :=
  ParabolicLayers.witness

/-- The *same* invariant eight-map probability giving the dimension gap assigns
zero measure to every proper real algebraic curve (not just to each quadratic).
Here `Polynomial (Polynomial ℝ)` is ℝ[x][y], so evaluates every bivariate polynomial. -/
theorem algebraic_witness_check :
    ∃ ν : Measure V, IsProbabilityMeasure ν ∧
      ν = Measure.sum (fun d => ENNReal.ofReal (1/8) • ν.map (F d)) ∧
      exactDimension (ν.map Prod.fst) 1 ∧ exactDimension ν (3/2) ∧
      3/2 < capped ∧
      ∀ P : Polynomial (Polynomial ℝ), P ≠ 0 →
        ν {p | (P.map (Polynomial.evalRingHom p.1)).eval p.2 = 0} = 0 := by
  refine ⟨ParabolicLayers.μ, ParabolicLayers.prob, ParabolicLayers.fixed,
    ParabolicLayers.projection_dimension, ParabolicLayers.plane_dimension, ?_,
    ParabolicLayers.algebraic_curve_null⟩
  change (3/2 : ℝ) < ParabolicLayers.prediction ParabolicLayers.H (Real.log 2) (Real.log 4)
  rw [ParabolicLayers.predicted.2.2.2]; norm_num

theorem direction_check (d : Letter) (x : V) :
    ((1, 2*(F d x).1) : V) = (2:ℝ) • A d (1, 2*x.1) :=
  ParabolicLayers.covariant d x

theorem rank_one_check {a b c u v t s r : ℝ}
    (ha : a ≠ 1) (hb : b ≠ 0) (hn : t ≠ 0 ∨ s ≠ 0) :
    (∀ x y : ℝ, a * (t * (a*x+u) + s * (b*y+c*x+v) + r)
      = c + b * (t*x + s*y + r)) ↔
      s = 0 ∧ t ≠ 0 ∧ b = a^2 ∧ c = a*t*u + a*(1-a)*r :=
  ParabolicLayers.classify ha hb hn

theorem change_check {a b c u t r : ℝ}
    (hb : b = a^2) (hc : c = a*t*u + a*(1-a)*r) (v x y : ℝ) :
    let P := fun z => t*z^2/2+r*z
    b*y+c*x+v-P (a*x+u) = a^2*(y-P x) + (v-P u) :=
  ParabolicLayers.straighten hb hc v x y

theorem field_check {I : Type*} [Nonempty I] {a b c u v : I → ℝ}
    (ha : ∀ i, a i ≠ 0) (ha' : ∀ i, a i ≠ 1) (hb : ∀ i, b i ≠ 0)
    (he : ∀ x y : ℝ, (∀ i, c i*x + (b i-a i)*y = 0) → x = 0)
    (hf : ¬∃ x y : ℝ, ∀ i, a i*x+u i=x ∧ b i*y+c i*x+v i=y)
    (p q w t s r : ℝ) :
    ((∃ x y : ℝ, p*x+q*y+w ≠ 0) ∧
      ∀ (i : I) (x y : ℝ),
        (p*(a i*x+u i)+q*(b i*y+c i*x+v i)+w)*(c i*(p*x+q*y+w)+b i*(t*x+s*y+r))
          = a i*(p*x+q*y+w)*(t*(a i*x+u i)+s*(b i*y+c i*x+v i)+r)) ↔
      p=0 ∧ q=0 ∧ w≠0 ∧ s=0 ∧ t≠0 ∧
      ∀ i, b i=(a i)^2 ∧ c i=a i*(t/w)*u i+a i*(1-a i)*(r/w) :=
  ParabolicLayers.rigidity ha ha' hb he hf p q w t s r

#print axioms algebraic_witness_check
#print axioms field_check
#print axioms example_check
#print axioms direction_check
#print axioms rank_one_check
#print axioms change_check
end CheckParabolicLayers
