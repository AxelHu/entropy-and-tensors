import ExtremeBalls.Perturb

/-! A one-point motion towards any target can retain all strict comparisons. Motion towards an optimizer without this point reduces the radius when the point is essential. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {W E : Type} [Fintype W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] {q : W → E} {i : W} {S : Finset W}

theorem nudge (q : W → E) (i : W) (y : E) :
    ∃ (h : W → E) (t : ℝ), Preserves q h ∧ 0 < t ∧ t < 1 ∧
      h i = (1-t) • q i + t • y ∧ dist (h i) (q i) = t * dist y (q i) ∧
        ∀ j, j ≠ i → h j = q j := by
  obtain ⟨ε,hε,he⟩ := stable q
  obtain ⟨t,ht,ht',hc⟩ := ToleranceClocks.Basin.small_mix (dist y (q i)) hε
  let h := fun j => if j = i then (1-t) • q i + t • y else q j
  have hv : h i = (1-t) • q i + t • y := if_pos rfl
  have hd : dist (h i) (q i) = t * dist y (q i) := by
    calc
      _ = dist ((1-t) • q i + t • y) ((1-t) • q i + t • q i) := by
        rw [hv,← add_smul,sub_add_cancel,one_smul]
      _ = _ := by rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]
  refine ⟨h,t,he _ ?_,ht,ht',hv,hd,fun _ e => if_neg e⟩
  intro j
  by_cases e : j=i
  · rwa [e,hd]
  simpa [h,e] using hε

theorem reduce_essential (h : bare q (S.erase i) < bare q S) (hi : i ∈ S) :
    ∃ f, Preserves q f ∧ bare f S < bare q S ∧ ∀ j, j ≠ i → f j = q j := by
  obtain ⟨x,hx⟩ := bare_attains q S
  obtain ⟨y,hy⟩ := bare_attains q (S.erase i)
  obtain ⟨f,t,hf,ht,ht',hv,_,he⟩ := nudge q i y
  have hr := (bare_nonneg _ _).trans_lt h
  have ht'' := (sub_pos.mpr ht').le
  refine ⟨f,hf,bare_lt hr (x:=(1-t) • x + t • y) ?_,he⟩
  intro j hj
  by_cases e : j=i
  · rw [e,hv,dist_add_right,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg ht'']
    have hl := mul_le_mul_of_nonneg_left (hx i hi) ht''
    nlinarith
  have cv := (convexOn_dist (q j) (convex_univ (𝕜:=ℝ))).2 (Set.mem_univ x)
    (Set.mem_univ y) ht'' ht.le (sub_add_cancel _ _)
  rw [he _ e,dist_comm]
  refine cv.trans_lt ?_
  simp only [smul_eq_mul,dist_comm x,dist_comm y]
  have hy' := (hy j (mem_erase.mpr ⟨e,hj⟩)).trans_lt h
  linarith [mul_le_mul_of_nonneg_left (hx j hj) ht'',mul_lt_mul_of_pos_left hy' ht]

end ExtremeBalls
