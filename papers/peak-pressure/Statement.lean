import PeakPressure

/-!
An independent formulation of the ordered SOSC theorem.  The statement below
uses only Mathlib plus the two displayed definitions. Packings of the first
coordinate are written using lifts to K.
-/
noncomputable section
namespace OrderedPlane

def exponent (K : Set (ℝ × ℝ)) (D : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → Prop) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    (∀ Q : Finset (ℝ × ℝ), (∀ p ∈ Q, ∀ q ∈ Q, D p q t) → (∀ p ∈ Q, p ∈ K) →
      (Q.card:ℝ) ≤ (2:ℝ) ^ ((s+ε)*t)) ∧
    ∃ Q : Finset (ℝ × ℝ), (∀ p ∈ Q, ∀ q ∈ Q, D p q t) ∧ (∀ p ∈ Q, p ∈ K) ∧
      (2:ℝ) ^ ((s-ε)*t) ≤ (Q.card:ℝ)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def F (a b c u v : ι → ℝ) (i : ι) (p : ℝ × ℝ) :=
  (a i * p.1 + u i, c i * p.1 + b i * p.2 + v i)

theorem ordered_sosc (a b c u v : ι → ℝ)
    (ha : ∀ i, 0 < |a i| ∧ |a i| < 1) (hb : ∀ i, 0 < |b i| ∧ |b i| ≤ |a i|)
    (K U : Set (ℝ × ℝ)) (R : ℝ) (hr : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : ∀ p ∈ K, ∃ i, ∃ q ∈ K, p = F a b c u v i q)
    (inK : ∀ i, ∀ p ∈ K, F a b c u v i p ∈ K)
    (hu : IsOpen U) (hit : (K ∩ U).Nonempty)
    (inU : ∀ i, ∀ p ∈ U, F a b c u v i p ∈ U)
    (hs : ∀ i j, ∀ p ∈ U, ∀ q ∈ U, F a b c u v i p = F a b c u v j q → i = j) :
    ∃ d s : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
      exponent K (fun p q t => |p.1-q.1| ≤ (2:ℝ)^(-t) → p = q) d ∧
      exponent K (fun p q t => |p.1-q.1| ≤ (2:ℝ)^(-t) → |p.2-q.2| ≤ (2:ℝ)^(-t) → p = q) s ∧
      ∀ t : ℝ, (∑ i, |a i| ^ d * |b i| ^ (t-d) = 1) ↔ t = s := by
  let L : PeakPressure.Family ι :=
    ⟨a,b,c,u,v,(fun i => -Real.logb 2 |a i|),(fun i => -Real.logb 2 |b i|),
      fun i => by rw [neg_neg,PeakPressure.dy,Real.rpow_logb (by norm_num) (by norm_num) (ha i).1],
      fun i => by rw [neg_neg,PeakPressure.dy,Real.rpow_logb (by norm_num) (by norm_num) (hb i).1]⟩
  have a0 : ∀ i, 0 < L.A i := by
    intro i
    apply neg_lt_neg_iff.mp
    apply PeakPressure.dy_strict.lt_iff_lt.mp
    rw [neg_zero,PeakPressure.dy_zero,← L.ratioA]
    exact (ha i).2
  have ab : ∀ i, L.A i ≤ L.B i := by
    intro i
    apply neg_le_neg_iff.mp
    apply PeakPressure.dy_strict.le_iff_le.mp
    rw [← L.ratioA, ← L.ratioB]
    exact (hb i).2
  exact L.ordered_formula a0 ab hr hR cur inK hu hit inU hs

#print axioms ordered_sosc

end OrderedPlane
