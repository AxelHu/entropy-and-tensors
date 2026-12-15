import DiagonalDimension.Invariance

/-! An arbitrary state-dependent mask is legitimate if unchanged by each individual move. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ J G K : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq J]
  [AddCommGroup G]

variable {μ : Law Ω} {ρ : Ω → J → Law Γ} {U : J → Ω → Γ → Ω}
    {c : Ω → K} {P : Ω → G} {Y : Ω → J → Γ → G} (r : Ω → Finset J)

def masked (Y : Ω → J → Γ → G) (x : Ω) (i : J) : Γ → G :=
  if i ∈ r x then Y x i else 0

def picked (U : J → Ω → Γ → Ω) (i : J) (x : Ω) (y : Γ) := if i ∈ r x then U i x y else x

theorem Stable.select (h : Stable μ ρ U c P Y)
    (hr : ∀ i x y, 0 < (ρ x i).p y → r (U i x y) = r x) :
    Stable μ ρ (picked r U) c P (masked r Y) where
  average i f := by
    let g (x : Ω) := if i ∈ r x then f x else 0
    let k (x : Ω) := if i ∈ r x then 0 else f x
    have e (x : Ω) : g x + k x = f x := by simp [g,k]; split <;> simp
    refine Eq.trans ?_ (Eq.trans (congrArg (· + mean μ k) (h.average i g))
      (by simp only [←mean_add,e]))
    simp only [←mean_add]
    refine mean_eq _ fun x _ => ?_
    rw [←mean_const (ρ x i) (k x),←mean_add]
    refine mean_eq _ fun y hy => ?_
    unfold g picked k
    rw [hr i x y hy]
    split <;> simp
  fixed i x y hy := by
    unfold picked
    split
    · exact h.fixed i x y hy
    · rfl
  effect i x y hy := by
    unfold picked masked
    split
    · exact h.effect i x y hy
    · simp
  same i x y hy := by
    unfold picked
    split
    · exact h.same i x y hy
    · rfl
  apart i x y hy j hj := by
    unfold picked
    split
    · unfold masked
      rw [hr i x y hy,h.apart i x y hy j hj]
    · rfl

end DiagonalDimension
