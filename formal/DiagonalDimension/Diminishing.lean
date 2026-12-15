import DiagonalDimension.PairCondition

/-! An independent additive perturbation increases entropy less after independent noise. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable {G : Type*} [AddCommGroup G] (μ : Law Ω) (ν : Law Γ) (X : Ω → G) (Y : Γ → G)

def join (f : Ω → G) (g : Γ → G) (p : Ω × Γ) := f p.1 + g p.2

def plus := (indep μ ν).H (join X Y)

theorem poly_add : (indep μ ν).H (finer (join X Y) (fun p => Y p.2)) = μ.H X + ν.H Y := by
  refine Eq.trans ?_ (H_indep μ ν X Y)
  refine (indep μ ν).H_congr fun a b => ?_
  simp only [finer,join,Prod.mk.injEq]
  constructor
  · rintro ⟨e,h⟩
    rw [h] at e
    exact ⟨add_right_cancel e,h⟩
  · rintro ⟨e,h⟩
    rw [e,h]
    exact ⟨rfl,rfl⟩

lemma plus_comm : plus μ ν X Y = plus ν μ Y X := by
  rw [plus,plus,←(maps_symm μ ν).entropy (join Y X)]
  congr 1
  funext t
  exact add_comm _ _

lemma plus_ge_left : μ.H X ≤ plus μ ν X Y := by
  have hh := CE_le (indep μ ν) Prod.snd (join X Y)
  rw [CE_snd] at hh
  have he (y : Γ) : μ.H (fun x => join X Y (x,y)) = μ.H X :=
    μ.H_congr fun x x' => by simp [join]
  simp_rw [he,mean_const] at hh
  exact hh

lemma plus_ge_right : ν.H Y ≤ plus μ ν X Y := by
  rw [plus_comm]
  exact plus_ge_left _ _ _ _

theorem plus_balance :
    plus μ ν X Y + CE (indep μ ν) (join X Y) (fun p => Y p.2) = μ.H X + ν.H Y := by
  rw [plus,←H_couple, poly_add]

variable {Δ : Type*} [Fintype Δ] (ρ : Law Δ) (Z : Δ → G)

lemma maps_triple :
    maps (indep (indep μ ν) ρ) (indep (indep μ ρ) ν)
      (fun w => ((w.1.1, w.2), w.1.2)) := by
  let e : (Ω × Γ) × Δ ≃ (Ω × Δ) × Γ :=
    ⟨fun w => ((w.1.1,w.2),w.1.2),fun w => ((w.1.1,w.2),w.1.2),fun _ => rfl,fun _ => rfl⟩
  exact maps_equiv _ _ e (fun w => by simp only [indep,e,Equiv.coe_fn_mk]; ring)

theorem diminishing :
    plus (indep μ ν) ρ (join X Y) Z - plus μ ν X Y ≤ plus μ ρ X Z - μ.H X := by
  have h1 := plus_balance (indep μ ν) ρ (join X Y) Z
  have h2 := plus_balance μ ρ X Z
  have h3 : CE (indep μ ρ) (join X Z) (fun p => Z p.2) ≤
      CE (indep (indep μ ν) ρ) (join (join X Y) Z) (fun p => Z p.2) := by
    let f (p : (Ω × Δ) × Γ) := join X Z p.1 + Y p.2
    let g (p : (Ω × Δ) × Γ) := Z p.1.2
    let k (p : (Ω × Δ) × Γ) := join X Z p.1
    have hm := (maps_triple μ ν ρ).ce f g
    have he : (fun p : (Ω × Γ) × Δ => f ((p.1.1,p.2),p.1.2)) = join (join X Y) Z := by
      funext
      exact add_right_comm _ _ _
    rw [he] at hm
    rw [hm]
    have ht := CE_coarse (indep (indep μ ρ) ν) (finer Prod.snd k) f g (by
      intro a b hab
      rcases Prod.mk.inj hab with ⟨ha,hb⟩
      exact congrArg₂ (· + ·) hb (congrArg Y ha))
    rw [CE_on_snd] at ht
    change mean ν (fun _ => CE (indep μ ρ) (join X Z) (fun p => Z p.2)) ≤ _ at ht
    rw [mean_const] at ht
    exact ht
  change _ + _ = plus μ ν X Y + _ at h1
  linarith

end DiagonalDimension
