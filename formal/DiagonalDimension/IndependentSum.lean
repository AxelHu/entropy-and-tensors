import DiagonalDimension.Diminishing
import DiagonalOverlap.Refresh

/-! Subadditivity of the entropy gain from an arbitrary finite list of independent translations. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ G A : Type*} [Fintype Ω] [Fintype Γ] [Fintype A] [DecidableEq A]

lemma single_update (ν : A → Law Γ) (a : A) :
    maps (indep (joint ν) (ν a)) (joint ν) (fun t => Function.update t.1 a t.2) := by
  intro f
  rw [mean_indep (joint ν) (ν a) (fun w y => f (Function.update w a y))]
  refine Eq.trans ?_ (mean_response ν {a} f)
  refine mean_eq _ fun w _ => ?_
  have he (z : A → Γ) : refresh {a} w z = Function.update w a (z a) := by
    funext i
    by_cases h : i = a
    · subst i; simp [refresh]
    · simp [h,refresh,Function.update_of_ne]
  unfold response
  simp_rw [he]
  exact (expect_at (α := fun _ : A => Γ) ν
    (fun i y => f (Function.update w a y)) a).symm

lemma update_first (μ : Law Ω) (ν : A → Law Γ) (a : A) :
    maps (indep (indep μ (joint ν)) (ν a)) (indep μ (joint ν))
      (fun t => (t.1.1,Function.update t.1.2 a t.2)) := by
  intro f
  refine (mean_indep (indep μ (joint ν)) (ν a) (fun t y => f (t.1, Function.update t.2 a y))).trans ?_
  rw [mean_indep μ (joint ν) (fun x w => mean (ν a)
    (fun y => f (x, Function.update w a y)))]
  refine Eq.trans ?_ (mean_indep μ (joint ν) (fun x w => f (x,w))).symm
  refine mean_eq _ fun x _ => ?_
  exact (mean_indep (joint ν) (ν a) (fun w y => f (x, Function.update w a y))).symm.trans
    (single_update ν a (fun z => f (x,z)))

variable [AddCommGroup G] (μ : Law Ω) (ν : A → Law Γ) (X : Ω → G) (Z : A → Γ → G)

def tally (s : Finset A) (w : A → Γ) := ∑ i ∈ s, Z i (w i)

lemma tally_fresh (s : Finset A) (a : A) (ha : a ∉ s) :
    plus μ (joint ν) X (tally Z (insert a s)) =
    plus (indep μ (joint ν)) (ν a) (join X (tally Z s)) (Z a) := by
  rw [plus,←(update_first μ ν a).entropy]
  unfold plus
  congr 1
  funext t
  simp only [join,tally,sum_insert ha,Function.update_self]
  have hh : (∑ i ∈ s, Z i (Function.update t.1.2 a t.2 i)) = ∑ i ∈ s, Z i (t.1.2 i) :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (show i ≠ a by
      intro h; exact ha (h ▸ hi))]
  rw [hh]
  abel

theorem sum_diminishing (s : Finset A) :
    plus μ (joint ν) X (tally Z s) ≤ μ.H X +
       ∑ i ∈ s, (plus μ (ν i) X (Z i) - μ.H X) := by
  induction s using Finset.induction_on with
  | empty =>
    have hh : join X (tally Z (∅ : Finset A)) = fun p => X p.1 := by
      funext; simp [join,tally]
    rw [sum_empty,add_zero,plus,hh,(maps_fst μ (joint ν)).entropy X]
  | @insert a s ha ih =>
    rw [sum_insert ha, tally_fresh μ ν X Z s a ha]
    linarith [diminishing μ (joint ν) X (tally Z s) (ν a) (Z a)]

end DiagonalDimension
