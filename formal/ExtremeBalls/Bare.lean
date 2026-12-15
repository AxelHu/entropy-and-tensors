import ExtremeBalls.Upper

/-! Untrimmed enclosing radii attain their minima. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {W E : Type} [NormedAddCommGroup E]
  {p q : W → E} {S T : Finset W} {u : ℝ}

def bare (p : W → E) (S : Finset W) := Real.sqrt (radiusSq p 0 S)

lemma bare_nonneg (p : W → E) (S : Finset W) : 0 ≤ bare p S := Real.sqrt_nonneg _

lemma bare_le (hu : 0 ≤ u) {x : E} (h : ∀ i ∈ S, dist (p i) x ≤ u) :
    bare p S ≤ u := by
  rw [bare,Real.sqrt_le_iff]
  refine ⟨hu,csInf_le ⟨0,fun _ ha => ha.1⟩ ⟨sq_nonneg _,∅,by simp,x,?_⟩⟩
  intro i hi _
  exact pow_le_pow_left₀ dist_nonneg (h i hi) _

lemma bare_empty (p : W → E) : bare p ∅ = 0 :=
  le_antisymm (bare_le (x:=0) le_rfl (by simp)) (bare_nonneg _ _)

lemma bare_single (p : W → E) (i : W) : bare p {i} = 0 :=
  le_antisymm (bare_le (x:=p i) le_rfl (by simp)) (bare_nonneg _ _)

lemma bare_lt (hu : 0 < u) {x : E} (h : ∀ i ∈ S, dist (p i) x < u) : bare p S < u := by
  obtain ⟨v,hv,hv',he⟩ := common (f:=fun i : ↥S => dist (p i) x) hu
    (fun i => h i i.property)
  exact lt_of_le_of_lt (bare_le hv.le (fun i hi => he ⟨i,hi⟩)) hv'

variable [Fintype W]

lemma bare_witness (h : bare p S < u) : ∃ x, ∀ i ∈ S, dist (p i) x < u := by
  have hu := (bare_nonneg _ _).trans_lt h
  rw [bare,Real.sqrt_lt (radius_nonneg _ _ _) hu.le] at h
  obtain ⟨D,hd,x,hx⟩ := fit_below h
  rw [Nat.le_zero,card_eq_zero] at hd
  subst D
  refine ⟨x,fun i hi => ?_⟩
  nlinarith [hx i hi (notMem_empty _)]

variable [ProperSpace E]

lemma bare_attains (p : W → E) (S : Finset W) :
    ∃ x, ∀ i ∈ S, dist (p i) x ≤ bare p S := by
  rcases eq_empty_or_nonempty S with rfl|hne
  · exact ⟨0,by simp⟩
  let f := fun x : E => S.sup' hne fun i => dist (p i) x
  have hf : Continuous f := Continuous.finset_sup'_apply (f:=fun i x => dist (p i) x)
    hne (by intro _ _; fun_prop)
  obtain ⟨i,hi⟩ := hne
  have hs : 0 ≤ bare p S := bare_nonneg _ _
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (p i) (bare p S + 1)).exists_isMinOn
    ⟨p i,Metric.mem_closedBall.mpr (by rw [dist_self]; linarith)⟩ hf.continuousOn
  refine ⟨x,fun j hj => ?_⟩
  by_contra! he
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min he (by linarith : bare p S < bare p S + 1))
  obtain ⟨y,hy⟩ := bare_witness hv
  have hm : y ∈ Metric.closedBall (p i) (bare p S+1) := by
    rw [Metric.mem_closedBall,dist_comm]
    exact (hy i hi).le.trans (hv'.le.trans (min_le_right _ _))
  have hlt : f y < v := (sup'_lt_iff _).mpr hy
  exact (hv'.trans_le (min_le_left _ _)).not_ge
    ((le_sup' (fun z => dist (p z) x) hj).trans ((hx hm).trans hlt.le))

end ExtremeBalls
