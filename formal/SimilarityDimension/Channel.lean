import SimilarityDimension.BitPrice
import DiagonalDimension.Partitions

/-! An information gain on nested labels dominates paired gains after conditioning on the common seed. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ X Y : Type*} [Fintype Ω] [Fintype Γ]

variable {B : Type*} [Fintype B] (μ : Law Ω) (ν : Law B) (σ : Law Γ)
    (r : Γ → Bool → Ω)

def channel (f : Ω → B → X) :=
  mi (indep μ ν) Prod.fst (fun z => f z.1 z.2)

lemma channel_eq (f : Ω → B → X) :
    channel μ ν f = (indep μ ν).H (fun z => f z.1 z.2) - mean μ (fun x => ν.H (f x)) := by
  rw [channel,mi_swap,mi,CE_fst]

lemma flatten (hr : ∀ b, maps σ μ (fun x => r x b)) :
    maps (indep σ (indep fair ν)) (indep μ ν) (fun w => (r w.1 w.2.1,w.2.2)) := by
  intro f
  rw [mean_indep σ (indep fair ν) (fun x y => f (r x y.1,y.2)),
    mean_indep μ ν (fun x y => f (x,y))]
  simp_rw [fun x => mean_indep fair ν (fun b y => f (r x b,y))]
  rw [mean_mul σ fair (fun x b => mean ν fun y => f (r x b,y))]
  simp_rw [fun b => hr b (fun u => mean ν fun y => f (u,y)),mean_const]

lemma channels_js (hr : ∀ b, maps σ μ (fun x => r x b)) (f : Ω → B → X) :
    mean σ (fun x => JS ν (fun b => f (r x b))) =
      mean σ (fun x => (indep fair ν).H (readBit (fun b => f (r x b)))) -
        mean μ (fun u => ν.H (f u)) := by
  simp_rw [JS,mi_swap (indep fair ν) Prod.fst,mi,CE_fst,readBit]
  rw [mean_sub]
  congr 1
  rw [mean_mul σ fair (fun x b => ν.H (f (r x b)))]
  simp_rw [fun b => hr b (fun u => ν.H (f u)),mean_const]

lemma H_diff_of {A : Type*} [Fintype A] (η : Law A) (f : A → X) (g : A → Y)
    (h : ∀ x y, f x = f y → g x = g y) : η.H f - η.H g = CE η g f := by
  rw [CE,H_swap,H_couple,CE_zero _ f g h,add_zero]

lemma mean_link (ρ : Law B) (f : Γ → B → X) (g : Γ → B → Y)
    (h : ∀ x y z w, f x y = f z w → g x y = g z w) :
    mean σ (fun x => ρ.H (f x)) - mean σ (fun x => ρ.H (g x)) ≤
      (indep σ ρ).H (fun w => f w.1 w.2) - (indep σ ρ).H (fun w => g w.1 w.2) := by
  rw [←mean_sub,H_diff_of _ _ _ (fun _ _ e => h _ _ _ _ e)]
  simp_rw [fun x => H_diff_of ρ (f x) (g x) (h x · x ·)]
  have he := CE_condition (indep σ ρ) (fun w => g w.1 w.2) Prod.fst (fun w => f w.1 w.2)
  rw [CE_swap,CE_on_fst] at he
  exact he

theorem channel_pair (hr : ∀ b, maps σ μ (fun x => r x b)) (f : Ω → B → X) (g : Ω → B → Y)
    (h : ∀ x y z w, f x y = f z w → g x y = g z w) :
    mean σ (fun x => JS ν (fun b => f (r x b)) - JS ν (fun b => g (r x b))) ≤
      channel μ ν f - channel μ ν g := by
  rw [mean_sub,channels_js μ ν σ r hr,channels_js μ ν σ r hr,channel_eq,channel_eq,
    ← (flatten μ ν σ r hr).entropy (fun w => f w.1 w.2),
    ← (flatten μ ν σ r hr).entropy (fun w => g w.1 w.2)]
  have he := mean_link σ (indep fair ν)
    (fun x => readBit (fun b => f (r x b))) (fun x => readBit (fun b => g (r x b)))
    (fun _ _ _ _ => h _ _ _ _)
  simp only [readBit] at he ⊢
  linarith

end SimilarityDimension
