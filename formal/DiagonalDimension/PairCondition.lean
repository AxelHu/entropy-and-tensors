import DiagonalDimension.PairLaw

/-! Conditioning a product on any function of the first or second coordinate. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω) (ν : Law Γ)

lemma post_left (k : Ω → K) {t : Ω × Γ} (ht : 0 < (indep μ ν).p t) :
    post (indep μ ν) (fun s => k s.1) t = indep (post μ k t.1) ν := by
  have hx := (maps_fst μ ν).positive ht
  have hh : μ.mass (cell k t.1) =
    (indep μ ν).mass (cell (fun s => k s.1) t) := ((maps_fst μ ν).prob_map k (k t.1)).symm
  have he : (post (indep μ ν) (fun s => k s.1) t).p = (indep (post μ k t.1) ν).p := by
    funext z
    rw [post_p _ _ ht]
    rw [←hh]
    simp only [indep, post_p μ k hx]
    split <;> ring
  exact (show ∀ a b : Law (Ω × Γ), a.p = b.p → a = b by
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ (h : a = b)
    subst b
    rfl) _ _ he

lemma CE_left (k : Ω → K) (f : Ω × Γ → X) :
    CE (indep μ ν) (fun s => k s.1) f = mean μ (fun x => (indep (post μ k x) ν).H f) := by
  rw [CE_eq]
  refine (mean_eq _ ?_).trans (maps_fst μ ν (fun x => (indep (post μ k x) ν).H f))
  intro t ht
  rw [post_left μ ν k ht]

lemma CE_right (k : Γ → K) (f : Ω × Γ → X) :
    CE (indep μ ν) (fun s => k s.2) f = mean ν (fun y => (indep μ (post ν k y)).H f) := by
  refine ((maps_symm ν μ).ce (fun s => k s.2) f).symm.trans ?_
  refine (CE_left ν μ k (fun s => f s.swap)).trans ?_
  exact mean_eq ν (fun y _ => (maps_symm (post ν k y) μ).entropy f)

lemma CE_on_fst (k : Ω × Γ → K) (f : Ω × Γ → X) :
    CE (indep μ ν) (finer Prod.fst k) f =
       mean μ (fun x => CE ν (fun y => k (x,y)) (fun y => f (x,y))) := by
  rw [←sub_eq_of_eq_add' (CE_chain (indep μ ν) Prod.fst k f), CE_fst, CE_fst]
  simp only [CE,finer,mean_sub]
  rfl

lemma CE_on_snd (k : Ω × Γ → K) (f : Ω × Γ → X) :
    CE (indep μ ν) (finer Prod.snd k) f =
       mean ν (fun y => CE μ (fun x => k (x,y)) (fun x => f (x,y))) := by
  rw [←sub_eq_of_eq_add' (CE_chain (indep μ ν) Prod.snd k f), CE_snd, CE_snd]
  simp only [CE,finer,mean_sub]
  rfl

end DiagonalDimension
