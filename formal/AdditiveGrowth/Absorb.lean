import AdditiveGrowth.Metric

/-! Loss from the mesh can be absorbed by reducing the power once. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

lemma absorb {c : ℝ} (hc : 0 < c) {C : ℕ} (hC : 0 < C) (d : ℕ) :
    ∃ K : ℝ, ∀ (n : ℕ) (x : ℝ), n * Real.log 2 ≤ x →
      d * Real.log (C * ((n:ℝ)+1)) ≤ K + c/2*x := by
  let t := c * Real.log 2 / (2*((d:ℝ)+1))
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < t := by unfold t; positivity
  have ht' : (d:ℝ) * t ≤ c/2 * Real.log 2 := by
    calc
      _ ≤ ((d:ℝ)+1) * t := by linarith
      _ = _ := by unfold t; field_simp
  refine ⟨(d:ℝ) * (Real.log (C / t) + t), ?_⟩
  intro n x hx
  have hm := Real.log_le_sub_one_of_pos (show 0 < t*((n:ℝ)+1) by positivity)
  have he : (C:ℝ)*((n:ℝ)+1) = C/t*(t*((n:ℝ)+1)) := by field_simp
  rw [he,Real.log_mul (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hx (half_pos hc).le,Nat.cast_nonneg (α:=ℝ) d]

variable {E : Type*} [NormedAddCommGroup E] {s : ℝ}

lemma translate {B : Finset E} (h : separated B s) (x : E) :
    separated (B + {x}) s ∧ #(B + {x}) = #B := by
  constructor
  · intro a ha b hb hn
    obtain ⟨a',ha',y,hy,rfl⟩ := mem_add.mp ha
    obtain ⟨b',hb',z,hz,rfl⟩ := mem_add.mp hb
    rw [mem_singleton] at hy hz
    subst y z
    rw [dist_add_right]
    exact h a' ha' b' hb' fun he => hn (by rw [he])
  · simp

omit [NormedAddCommGroup E] in
lemma many_terms {ι : Type*} {I : Finset ι} {A : ι → Finset E}
    (h : ∀ i ∈ I, 2 ≤ #(A i)) : #I * Real.log 2 ≤ ∑ i ∈ I, Real.log #(A i) := by
  have he := sum_le_sum (s := I) (f := fun _ => Real.log 2)
    (g := fun i => Real.log #(A i)) fun i hi =>
    Real.log_le_log (by norm_num) (by exact_mod_cast h i hi)
  simpa [nsmul_eq_mul] using he

end AdditiveGrowth
