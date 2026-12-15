import ToleranceClocks.Gap
import ToleranceClocks.Quadratic
import ToleranceClocks.Program
import ToleranceClocks.Transfer

/-! All finite convex-set nerves admit interval clocks, without any general-position hypothesis. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [Fintype V] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Family V} {C : V → Set E}

theorem program_exists (m : Model V E K) : ∃ p : Basin V E, p.FitsSets K := by
  obtain ⟨q,hq,hq',hq''⟩ := basement m.cp m.ne
  obtain ⟨b,hb,h⟩ := m.gap
  let a := 3 / b
  have ha : 0 < a := by unfold a; positivity
  let fee (i : Option V) (x : E) := i.elim (q x) (fun v => q x + a * depth (m.C v) x)
  have hc (i : Option V) : Continuous (fee i) := by
    cases i with
    | none => exact hq
    | some j => exact hq.add (continuous_const.mul (depth_cont (m.C j)))
  have hv (i : Option V) : StrictConvexOn ℝ Set.univ (fee i) := by
    cases i with
    | none => exact hq'
    | some j =>
      exact hq'.add_convexOn ((depth_convex (m.finite j) (m.convex j)).smul ha.le)
  refine ⟨⟨m.X,m.cp,m.cv,m.ne,fee,hc,hv⟩,hq'',?_,?_⟩
  · intro S hs
    obtain ⟨x,hx,he⟩ := m.yes S hs
    refine ⟨x,hx,?_⟩
    intro i hi
    change q x + a * depth (m.C i) x < 1
    rw [depth_zero (he i hi),mul_zero,add_zero]
    exact (hq'' x hx).2
  intro S hs x hx
  obtain ⟨i,hi,he⟩ := h S hs x hx
  refine ⟨i,hi,?_⟩
  change 3 < q x + a * depth (m.C i) x
  have eq : a * b = 3 := div_mul_cancel₀ _ hb.ne'
  linarith [(hq'' x hx).1,mul_lt_mul_of_pos_left he ha]

variable [FiniteDimensional ℝ E]

theorem convex_clock (h : Realizes C K) : Presented K (Module.finrank ℝ E) := by
  obtain ⟨m⟩ := compact_model h
  obtain ⟨_,hp⟩ := program_exists m
  exact Basin.present hp

variable [DecidableEq V]

theorem convex_transfer (h : Realizes C K) (t : ℕ) :
    Presented (tolerance t K) (eta (Module.finrank ℝ E + 1) (t+1) - 1) :=
  transfer (convex_clock h) t

theorem convex_tolerance (h : Realizes C K) (t : ℕ) :
    Collapses (eta (Module.finrank ℝ E + 1) (t+1) - 1) (tolerance t K) :=
  collapse (convex_transfer h t)

#print axioms convex_clock
#print axioms convex_transfer
#print axioms convex_tolerance

end ToleranceClocks
