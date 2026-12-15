import ValuedHulls.Perturb

/-! Choose the first coefficient occurring anywhere and maximize its valuation.
There are already many optima with the same omitted point. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B I K Γ : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
  [Field K] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}
  {V : Pos B I → I → K[X]} {π : Equiv.Perm (Pos B I)} {σ : B × I → B}
  {n : ℕ} {a : Γ}

def height (ν : Valuation K Γ) (n : ℕ) (P : K[X]) := ν (P.coeff n)

structure Peak (ν : Valuation K Γ) (V : Pos B I → I → K[X]) (n : ℕ) (a : Γ) : Prop where
  pos : 0 < a
  low : ∀ π σ, ∀ j < n, (score V π σ).coeff j = 0
  high : ∀ π σ, height ν n (score V π σ) ≤ a

def winners (ν : Valuation K Γ) (V : Pos B I → I → K[X]) (π : Equiv.Perm (Pos B I))
    (n : ℕ) (a : Γ) := large (batch V π) (height ν n) a

@[simp] lemma mem_winners : σ ∈ winners ν V π n a ↔ a ≤ height ν n (score V π σ) :=
  mem_large

lemma Peak.many (p : Peak ν V n a) (hw : (winners ν V π n a).Nonempty) :
    (Fintype.card B).factorial ^ Fintype.card I ≤ #(winners ν V π n a) := by
  apply large_count _ _ _ hw
  · simpa [height] using p.pos
  · intro x
    simp [height]
  intro x y
  simpa only [height,coeff_add] using ν.map_add (x.coeff n) (y.coeff n)

theorem peak_exists (ν : Valuation K Γ) (v : Pos B I → I → K) :
    ∃ n a π, Peak ν (deform v) n a ∧ (winners ν (deform v) π n a).Nonempty := by
  have h : ∃ j, ∃ ρ τ, (score (deform v) ρ τ).coeff j ≠ 0 :=
    ⟨_,_,_,coeff_natTrailingDegree_ne_zero.mpr (start v)⟩
  let m := Nat.find h
  obtain ⟨ρ,τ,h₀⟩ := Nat.find_spec h
  let f := fun p : Equiv.Perm (Pos B I) × (B × I → B) =>
    height ν m (score (deform v) p.1 p.2)
  obtain ⟨⟨π,σ⟩,_,hm⟩ := exists_max_image univ f ⟨(ρ,τ),mem_univ _⟩
  refine ⟨m,f (π,σ),π,⟨?_,?_,?_⟩,σ,mem_winners.mpr le_rfl⟩
  · exact (ν.pos_iff.mpr h₀).trans_le (hm (ρ,τ) (mem_univ _))
  · intro ρ' τ' j hj
    by_contra hn
    exact Nat.find_min h hj ⟨ρ',τ',hn⟩
  exact fun ρ' τ' => hm (ρ',τ') (mem_univ _)

end ValuedHulls
