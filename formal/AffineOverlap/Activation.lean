import AffineOverlap.Euclidean

/-! Activation weights compare actual guard energy to total energy on exactly the same cells. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω E ι : Type*} [NormedAddCommGroup E] [Fintype ι]

variable [Fintype Ω] {μ : Law Ω} (P : Pairing μ) (f : ι → Ω → E)

def activated (p : ι → ℝ) := ∑ i, p i * P.avg (fun x y => ‖f i x - f i y‖^2)

theorem activation (p : ι → ℝ) (c : ℝ) (hp : ∀ i, c ≤ p i) (hq : ∀ i, p i ≤ 1) :
    c * P.avg (sqDist f) ≤ activated P f p ∧ activated P f p ≤ P.avg (sqDist f) := by
  have h (i : ι) : 0 ≤ P.avg (fun x y => ‖f i x - f i y‖^2) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (P.nn x y) (sq_nonneg _)
  unfold activated sqDist
  rw [P.sums _ (fun i x y => ‖f i x - f i y‖^2),mul_sum]
  exact ⟨sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hp i) (h i)),
    sum_le_sum (fun i _ => mul_le_of_le_one_left (h i) (hq i))⟩

variable (F : ℕ → ι → Ω → E)
  (growth : ∀ j x y, 4*sqDist (F j) x y ≤ sqDist (F (j+1)) x y)
  {K : Type*} (key : ℕ → Ω → K)

def common (μ : Law Ω) (key : ℕ → Ω → K) (j : ℕ) := within μ (key j)

include growth in
lemma moving_near (ν : Law Ω) (n : ℕ)
    (hd : ∀ j < n, ∀ x y, key j x = key j y → sqDist (F j) x y ≤ 1) :
    near (moving F growth) (common ν key) n := by
  intro j hj x y hp
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow]
    exact hd j hj x y (within_cell ν (key j) hp).symm⟩

include growth in
theorem active_bounds (ν : Law Ω) (a n : ℕ) (p : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hp : ∀ i, c ≤ p i) (hq : ∀ i, p i ≤ 1)
    (hd : ∀ j < n, ∀ x y, key j x = key j y → sqDist (F j) x y ≤ 1) :
    let total := ∑ j ∈ range n, activated (common ν key j) (F j) p
    total ≤ budget 0 * rate ν ∧
    c * lengthSum (moving F growth) (common ν key) n ≤
        c * (budget a * rate ν) + 2^a * total := by
  let D := moving F growth
  let Q := common ν key
  have h := moving_near F growth key ν n hd
  have hq' := second_budget D Q n h
  have ht := length_trade D Q a n h
  have he j : (Q j).avg (fun x y => D.d j x y ^ 2) = (Q j).avg (sqDist (F j)) := by
    simp only [D, moving_sq]
  have hup : (∑ j ∈ range n, activated (Q j) (F j) p) ≤ squareSum D Q n :=
    sum_le_sum fun j _ => (activation (Q j) (F j) p c hp hq).2.trans_eq (he j).symm
  have hlo : c * squareSum D Q n ≤ ∑ j ∈ range n, activated (Q j) (F j) p := by
    rw [squareSum,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [he j]
    exact (activation (Q j) (F j) p c hp hq).1
  refine ⟨hup.trans hq', (mul_le_mul_of_nonneg_left ht hc).trans ?_⟩
  rw [mul_add,mul_left_comm c (2^a)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hlo (by positivity)) _

end AffineOverlap
