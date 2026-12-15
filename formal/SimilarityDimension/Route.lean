import SimilarityDimension.Atlas

/-! Deterministic infinite refinement path. All estimates below are on finite initial segments. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real AffineOverlap
variable {Ω R I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

namespace Atlas
variable {D : Atlas Ω R I J} {s m : ℕ}

structure Route (D : Atlas Ω R I J) (s m : ℕ) where
  k : ℕ → Ω → Ω
  l : ℕ → Ω → Ω
  root : k 0 = D.start s
  cell : ∀ j, D.Cell (s+j) (k j)
  step : ∀ j, D.Step (s+j) m (k j) (l j) (k (j+1))

def route (D : Atlas Ω R I J) (s m : ℕ) : D.Route s m :=
  let H (j : ℕ) := {k : Ω → Ω // D.Cell (s+j) k}
  let advance (j : ℕ) (k : H j) := D.step m k.property
  let half (j : ℕ) (k : H j) := (advance j k).choose
  let next (j : ℕ) (k : H j) : H (j+1) :=
    ⟨(advance j k).choose_spec.choose,(advance j k).choose_spec.choose_spec.2⟩
  let p : ∀ j, H j := Nat.rec (motive:=H) ⟨D.start s,D.start_cell s⟩ next
  ⟨fun j => (p j).val,fun j => half j (p j),rfl,fun j => (p j).property,
    fun j => Classical.choice (advance j (p j)).choose_spec.choose_spec.1⟩

namespace Route
variable (P : D.Route s m)

def key (i : ℕ) := if i % 2 = 0 then P.k (i/2) else P.l (i/2)
def width (I J : Type*) [Fintype I] [Fintype J] := max (tileWidth I) (tileWidth J)

lemma even (j : ℕ) : P.key (2*j) = P.k j := by simp [key]
lemma odd (j : ℕ) : P.key (2*j+1) = P.l j := by
  rw [key,if_neg (by omega),show (2*j+1)/2 = j by omega]

lemma cuts (i : ℕ) : Cuts (width I J) (P.key i) (P.key (i+1)) := by
  obtain ⟨j,h⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
  rcases h with rfl|rfl
  · rw [P.even,P.odd]
    exact ⟨(P.step j).move.ref, fun x => ((P.step j).move.arity x).trans (le_max_left _ _)⟩
  · rw [P.odd,show 2*j+1+1=2*(j+1) by omega,P.even]
    exact ⟨(P.step j).stay.ref, fun x => ((P.step j).stay.arity x).trans (le_max_right _ _)⟩

lemma refines (i j : ℕ) (h : i ≤ j) (x y : Ω) : P.key j x = P.key j y →
    P.key i x = P.key i y := by
  induction j, h using Nat.le_induction with
  | base => exact id
  | succ j _ ih => exact fun e => ih ((P.cuts j).ref x y e)

def fixedCost (j : ℕ) := D.μ.H (P.k (j+1)) - D.μ.H (P.l j)
def movingCost (j : ℕ) := D.μ.H (P.l j) - D.μ.H (P.k j)

lemma total (T : ℕ) :
    D.μ.H (P.k T) = D.μ.H (D.start s) + (∑ j ∈ range T, P.fixedCost j) +
      ∑ j ∈ range T, P.movingCost j := by
  induction T with
  | zero => simp [P.root]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,fixedCost,movingCost]
    linarith

end Route
end Atlas

end SimilarityDimension
