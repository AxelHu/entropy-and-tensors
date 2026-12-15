import WeakEmbeddings.Initial
import AffineEmbeddings.Binary

/-! Start the binary rate improvement from one nonconstant affine image. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {A B : Type*} {φ : B → Sim E} {ψ : A → Sim F}
    {X : Set E} {Y : Set F} {f : Emb E F} {x y z : E}

lemma binary [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Fintype A]
    {ϕ : Bool → Sim E} {α b M : ℝ} (hX : Attr ϕ X) (hα : ∀ i, (ϕ i).r = α)
    (hY : Attr ψ Y) (hc : Clusters ψ Y) (hs : NoSegment Y) (hab : α < b) (hM : M < 1)
    (hb : ∀ i, b ≤ (ψ i).r ∧ (ψ i).r ≤ M)
    (hf : Set.MapsTo (ev f) X Y) (hx : x ∈ X) (hy : y ∈ X) (hne : ev f x ≠ ev f y) :
    ∃ n : ℕ, 0 < n ∧ ∃ v : List A, α^n = (word ψ v).r := by
  obtain ⟨DX,hDX,hx'⟩ := hX.bds
  obtain ⟨DY,_,hy'⟩ := hY.bds
  let D := max DX DY
  have hD : 1 ≤ D := hDX.trans (le_max_left _ _)
  let ρ := ‖f.1‖+1
  have hr : 0 < ρ := by unfold ρ; positivity
  let m : World E F A :=
    ⟨ϕ,X,hX,inferInstance,x,hx,α,hα,ψ,Y,hY,b,M,hab,hM,
      fun i => (hb i).1,fun i => (hb i).2,hc,hs,D,hD,
      fun i hi j hj => (hx' i hi j hj).trans (le_max_left _ _),
      fun i hi j hj => (hy' i hi j hj).trans (le_max_right _ _),
      sizeOn X f/ρ,
      div_pos (sizeOn_pos hx hy hne) hr⟩
  obtain ⟨θ,ht,hg⟩ := World.start (m:=m) (f:=f) hr ⟨op_upper f,
    (div_mul_cancel₀ (sizeOn X f) hr.ne').le⟩ hf
  by_contra! hnr
  exact World.no_growth (m:=m) hnr ht hg


end WeakEmbeddings
