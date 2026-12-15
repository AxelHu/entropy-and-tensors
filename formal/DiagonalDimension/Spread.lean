import DiagonalDimension.Aperture

/-! Additive paired variance for independent finite increments. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma maps.spread_eq {μ : Law Ω} {ν : Law Γ} {u : Ω → Γ} (hu : maps μ ν u) (f : Γ → ℝ) :
    spread μ (fun x => f (u x)) = spread ν f :=
  maps_pair _ _ hu hu (fun z => (f z.1 - f z.2)^2)

theorem spread_eq (μ : Law Ω) (f : Ω → ℝ) :
    spread μ f = 2 * (mean μ (fun x => f x ^ 2) - mean μ f ^ 2) := by
  simp only [spread,sub_sq,mean_add,mean_sub,mul_assoc,mean_left,
    mean_factor μ μ f f,maps_fst μ μ (fun x => f x ^ 2),maps_snd μ μ (fun x => f x ^ 2)]
  ring

theorem spread_join (μ : Law Ω) (ν : Law Γ) (f : Ω → ℝ) (g : Γ → ℝ) :
    spread (indep μ ν) (join f g) = spread μ f + spread ν g := by
  unfold join
  simp only [spread_eq,add_sq,mean_add,mul_assoc,mean_left,
    mean_factor μ ν f g,maps_fst μ ν (fun x => f x ^ 2),maps_snd μ ν (fun x => g x ^ 2),
    maps_fst μ ν f,maps_snd μ ν g]
  ring

omit [Fintype J] [Fintype Γ] in
lemma tally_new {G : Type*} [AddCommGroup G] (Z : J → Γ → G)
    (S : Finset J) (a : J) (h : a ∉ S) :
    (fun p : (J → Γ) × Γ => tally Z (insert a S) (Function.update p.1 a p.2)) =
    join (tally Z S) (Z a) := by
  funext p
  simp only [tally,join,sum_insert h,Function.update_self]
  rw [add_comm]
  exact congrArg (· + Z a p.2) (sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ a from fun he => h (he ▸ hj))])

variable (ν : J → Law Γ) (Z : J → Γ → ℝ)

theorem spread_tally (S : Finset J) :
    spread (joint ν) (tally Z S) = ∑ i ∈ S, spread (ν i) (Z i) := by
  induction S using Finset.induction_on with
  | empty => simp [spread,tally]
  | @insert a S ha ih =>
    rw [←(single_update ν a).spread_eq,tally_new _ S a ha,
      spread_join,ih,sum_insert ha,add_comm]

end DiagonalDimension
