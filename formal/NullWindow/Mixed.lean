import NullWindow.Selector

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {E F : Submodule K W}

lemma commute_tail (f : Alt K W (h+2)) (x y : W)
    (hxy : (f.curryLeft x).curryLeft y = 0) :
    (f.curryLeft y).curryLeft x = 0 := by
  have t := f.curryLeft_same (x+y)
  rw [map_add f.curryLeft,map_add] at t
  change ((f.curryLeft x).curryLeft x + (f.curryLeft y).curryLeft x) +
      ((f.curryLeft x).curryLeft y + (f.curryLeft y).curryLeft y) = 0 at t
  rw [f.curryLeft_same,f.curryLeft_same,hxy] at t
  simpa using t

lemma split_mixed (hEF : Disjoint E F) (f : Alt K W (h+2))
    (hf : ∀ x ∈ E, ∀ y ∈ F, (f.curryLeft x).curryLeft y = 0) :
    f ∈ strip E _ ⊔ strip F (h+2) := by
  obtain ⟨P,hP,hR,hI⟩ := selector E F
  let g := LinearMap.id - P
  refine Submodule.mem_sup.mpr ⟨f.compLinearMap g, ?_, f-f.compLinearMap g, ?_,
    add_sub_cancel ..⟩
  · apply in_strip.mpr
    intro x hx
    have hx' : g x = 0 := by
      have := hI x hx
      rwa [hEF.eq_bot, Submodule.mem_bot] at this
    rw [LinearMap.mem_ker,AlternatingMap.curryLeft_compLinearMap,hx',map_zero]
    rfl
  apply in_strip.mpr
  intro y hy
  have hy' : g y = y := by
    change y - P y = y
    rw [LinearMap.mem_ker.mp (hP hy),sub_zero]
  have hr : E ≤ (f.curryLeft y).curryLeft.ker :=
    fun x hx => commute_tail f x y (hf x hx y hy)
  change (f-f.compLinearMap g).curryLeft y = 0
  have e : (f.curryLeft y).compLinearMap g = f.curryLeft y := by
    refine AlternatingMap.ext fun t => agree (f.curryLeft y) E.mkQ
      (by rw [Submodule.ker_mkQ];exact hr) (g ∘ t) t ?_
    intro i
    change E.mkQ (t i - P (t i)) = _
    rw [map_sub,show E.mkQ (P (t i)) = 0 from
      (Submodule.Quotient.mk_eq_zero E).mpr (hR (LinearMap.mem_range_self P _)), sub_zero]
  have he : (f-f.compLinearMap g).curryLeft y =
      f.curryLeft y - (f.compLinearMap g).curryLeft y := by ext; rfl
  rw [he,AlternatingMap.curryLeft_compLinearMap,hy',e,sub_self]

end NullWindow
end
