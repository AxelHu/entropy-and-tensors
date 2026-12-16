import PowerCrust.Global
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Real analyticity on all of Euclidean space. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

lemma analytic_controls (x : E) :
    AnalyticAt ℝ (fun z : E => z.1) x ∧
    AnalyticAt ℝ (fun z : E => z.2.1) x ∧
    AnalyticAt ℝ (fun z : E => z.2.2) x := by
  let v := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt _,
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp v).analyticAt _,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp v).analyticAt _⟩

lemma F_analytic (x : E) : AnalyticAt ℝ F x := by
  have ⟨a,b,c⟩ := analytic_controls x
  exact (analyticAt_const (v:=p^2) |>.mul a).prod
    ((analyticAt_const (v:=p^8) |>.mul b).prod (analyticAt_const (v:=p^3) |>.mul c))

lemma G_analytic (x : E) : AnalyticAt ℝ G x := by
  have ⟨a,b,c⟩ := analytic_controls x
  have h : AnalyticAt ℝ Q x :=
    ((a.pow 2).div ((analyticAt_const (v:=(1:ℝ))).add (a.pow 2))
      (show (1:ℝ)+x.1^2 ≠ 0 by positivity)).add b
  have e := analyticAt_const (v:=p) (x:=x) (𝕜:=ℝ)
  exact (analyticAt_const (v:=p^2) |>.mul h).prod
    ((e.sub (analyticAt_const (v:=p^2) |>.mul a)).prod
      (e.add (analyticAt_const (v:=p^3) |>.mul c)))

theorem onto3 : Function.Surjective F ∧ Function.Surjective G := by
  constructor
  · rintro ⟨x,y,z⟩
    refine ⟨(x/p^2,y/p^8,z/p^3),?_⟩
    norm_num [F,p]
    all_goals ring_nf
    all_goals simp
  · rintro ⟨x,y,z⟩
    let a := (p-y)/p^2
    refine ⟨(a,x/p^2-φ a,(z-p)/p^3),?_⟩
    dsimp [G,Q]
    apply Prod.ext
    · dsimp [p]
      ring
    · apply Prod.ext <;> dsimp [a,p] <;> ring
end

end PowerCrust
