import DiagonalDimension.LawMap
import DiagonalDimension.Support

/-! Components of product laws and finite conditional entropy identities. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω) (ν : Law Γ)

lemma prob_pair (f : Ω → X) (g : Γ → Y) (x : X) (y : Y) :
    prob (indep μ ν) (fun t => (f t.1,g t.2)) (x,y) = prob μ f x * prob ν g y := by
  rw [←indicator,←indicator,←indicator,←mean_factor]
  exact mean_eq _ fun t _ => by
    by_cases hx : f t.1 = x <;> by_cases hy : g t.2 = y <;> simp [hx,hy]

theorem H_indep (f : Ω → X) (g : Γ → Y) :
    (indep μ ν).H (fun t => (f t.1,g t.2)) = μ.H f + ν.H g := by
  rw [H_mean,H_mean,H_mean,←maps_fst μ ν (fun x => -Real.log (prob μ f (f x))),
    ←maps_snd μ ν (fun y => -Real.log (prob ν g (g y))),←mean_add]
  refine mean_eq _ fun t ht => ?_
  have hx := (maps_fst μ ν).positive ht
  have hy := (maps_snd μ ν).positive ht
  rw [prob_pair,Real.log_mul (prob_pos μ f hx).ne' (prob_pos ν g hy).ne',neg_add]

lemma post_fst (t : Ω × Γ) (ht : 0 < (indep μ ν).p t) (f : Ω × Γ → X) :
    (post (indep μ ν) Prod.fst t).H f = ν.H (fun y => f (t.1,y)) := by
  have hx : 0 < μ.p t.1 :=
    pos_of_mul_pos_left ht (ν.nn _)
  have hh : maps ν (post (indep μ ν) Prod.fst t) (fun y => (t.1,y)) := by
    intro g
    have hp : (indep μ ν).mass (cell Prod.fst t) = μ.p t.1 := by
      have he := (maps_fst μ ν).prob_map id t.1
      have hs : cell id t.1 = {t.1} := by ext; simp
      change _ = μ.mass (cell id t.1) at he
      rw [hs,mass,sum_singleton] at he
      exact he
    rw [mean,mean,Fintype.sum_prod_type]
    simp_rw [post_p _ Prod.fst ht, hp]
    rw [sum_eq_single t.1]
    · exact sum_congr rfl fun y _ => by
        simp only [ite_true,indep,mul_div_cancel_left₀ _ hx.ne']
    · intro x _ he
      simp [he]
    · simp
  exact (hh.entropy f).symm

theorem CE_fst (f : Ω × Γ → X) :
    CE (indep μ ν) Prod.fst f = mean μ (fun x => ν.H (fun y => f (x,y))) := by
  rw [CE_eq]
  exact (mean_eq _ fun t ht => post_fst μ ν t ht f).trans
    (maps_fst μ ν (fun x => ν.H (fun y => f (x,y))))

theorem CE_snd (f : Ω × Γ → X) :
    CE (indep μ ν) Prod.snd f = mean ν (fun y => μ.H (fun x => f (x,y))) := by
  exact ((maps_symm ν μ).ce Prod.snd f).symm.trans
    (CE_fst ν μ (fun t => f t.swap))

end DiagonalDimension
