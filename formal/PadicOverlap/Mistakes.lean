import PadicOverlap.Cover

/-! Pairwise independence of prediction errors suffices. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {Ω K Z ι : Type*} [Fintype Ω] [Fintype ι]
  (μ : Law Ω) (k : Ω → K) (d : Ω → Z) (E : ι → Finset Ω)

def Apart := ∀ i j, i ≠ j → μ.mass (E i ∩ E j) ≤ μ.mass (E i) * μ.mass (E j)

def leftSide (z : ι × ι × Bool × Bool) : Finset Ω :=
  if z.1 = z.2.1 then ∅ else
    (if z.2.2.1 then E z.1 else univ) ∩ (if z.2.2.2 then E z.2.1 else univ)

def rightSide (z : ι × ι × Bool × Bool) : Finset Ω :=
  leftSide E (z.1, z.2.1, !z.2.2.1, !z.2.2.2)

def DoubleError :=
    ∀ x y, k x = k y → d x ≠ d y → ∃ i j, i ≠ j ∧
        (x ∈ E i ∨ y ∈ E i) ∧ (x ∈ E j ∨ y ∈ E j)

omit [Fintype ι] in
lemma mistake_cover (h : DoubleError k d E) :
    Covers k d (leftSide E) (rightSide E) := by
  intro x y hk hd
  obtain ⟨i, j, hne, hi, hj⟩ := h x y hk hd
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact ⟨(i,j,true,true), by simp [rightSide, leftSide, hne, hi, hj]⟩
  · exact ⟨(i,j,true,false), by simp [rightSide, leftSide, hne, hi, hj]⟩
  · exact ⟨(i,j,false,true), by simp [rightSide, leftSide, hne, hi, hj]⟩
  · exact ⟨(i,j,false,false), by simp [rightSide, leftSide, hne, hi, hj]⟩

def pair (e : ι → ℝ) (i j : ι) := if i = j then 0 else Real.sqrt (e i * e j)

omit [Fintype ι] in
lemma side_bound (h : μ.Apart E) (i j : ι) (x y : Bool) :
    Real.sqrt (μ.mass (leftSide E (i,j,x,y)) * μ.mass (rightSide E (i,j,x,y))) ≤
       pair (fun a => μ.mass (E a)) i j := by
  by_cases hj : i = j
  · simp [leftSide, rightSide, hj, pair]
  · have h' := Real.sqrt_le_sqrt (h i j hj)
    cases x <;> cases y <;> simp [pair, rightSide, leftSide, hj, h', mul_comm]

lemma pair_sum (h : μ.Apart E) :
    (∑ z, Real.sqrt (μ.mass (leftSide E z) * μ.mass (rightSide E z))) ≤
     4 * ∑ i, ∑ j, pair (fun a => μ.mass (E a)) i j := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply le_trans (b := ∑ _x : Bool, ∑ _y : Bool, pair (fun a => μ.mass (E a)) i j)
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ => μ.side_bound E h i j x y
  · simp; linarith

theorem one_step [Fintype Z] (h : μ.Apart E) (conflict : DoubleError k d E) :
    μ.H (finer k d) - μ.H k ≤
      8 * Real.sqrt (Fintype.card Z : ℝ) * ∑ i, ∑ j, pair (fun a => μ.mass (E a)) i j := by
  apply le_trans (μ.entropy_cover k d _ _ (mistake_cover k d E conflict))
  apply le_trans (mul_le_mul_of_nonneg_left (μ.pair_sum E h)
    (show 0 ≤ 2 * Real.sqrt (Fintype.card Z : ℝ) by positivity))
  exact le_of_eq (by ring)

end Law

end PadicOverlap
