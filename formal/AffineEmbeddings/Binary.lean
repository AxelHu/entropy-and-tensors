import AffineEmbeddings.Rigidity

/-! Start the compact dynamics from an affine map nonconstant on the binary attractor. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {A B : Type*} {φ : B → Sim E} {ψ : A → Sim F}
    {X : Set E} {Y : Set F} {f : Emb E F} {x y z : E}

lemma op_upper (f : Emb E F) : Model.Upper (‖f.1‖+1) f := by
  intro u
  exact (f.1.le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg u))

lemma Model.initial {m : Model E F A} {ρ : ℝ} (hp : 0 < ρ) (hf : m.Fits f)
    (hu : Model.Upper ρ f) (hl : m.κ*ρ ≤ sizeOn m.X f) : Nonempty m.State := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos m.rp hp) m.alt
  have hs : m.radius ρ (List.replicate n false) < 1 := by
    rw [radius,m.word_ratio,List.length_replicate,div_lt_one m.rp,mul_comm]
    exact (lt_div_iff₀ hp).mp hn
  exact ⟨⟨_,_,Model.start hp hf hu hl hs⟩⟩

lemma binary [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Fintype A]
    {ϕ : Bool → Sim E} {α b M : ℝ} (hX : Attr ϕ X) (hα : ∀ i, (ϕ i).r = α)
    (hY : Attr ψ Y) (hsep : Separate ψ Y) (hab : α < b) (hM : M < 1)
    (hb : ∀ i, b ≤ (ψ i).r ∧ (ψ i).r ≤ M)
    (hf : Set.MapsTo (ev f) X Y) (hx : x ∈ X) (hy : y ∈ X) (hne : ev f x ≠ ev f y) :
    ∃ n : ℕ, 0 < n ∧ ∃ v : List A, α^n = (word ψ v).r := by
  obtain ⟨g,hg,hgap⟩ := hsep.gap hY
  obtain ⟨DX,hDX,hx'⟩ := hX.bds
  obtain ⟨DY,_,hy'⟩ := hY.bds
  let D := max DX DY
  have hD : 1 ≤ D := hDX.trans (le_max_left _ _)
  have hp : 0 < D := zero_lt_one.trans_le hD
  let ρ := ‖f.1‖+1
  have hr : 0 < ρ := by unfold ρ; positivity
  let m : Model E F A :=
    ⟨ϕ,X,hX,inferInstance,x,hx,α,hα,ψ,Y,hY,b,M,hab,hM,
      fun i => (hb i).1,fun i => (hb i).2,g,hg,hgap,D,hD,
      fun i hi j hj => (hx' i hi j hj).trans (le_max_left _ _),
      fun i hi j hj => (hy' i hi j hj).trans (le_max_right _ _),
      g/D,div_pos hg hp,(div_mul_cancel₀ _ hp.ne').le,sizeOn X f/ρ,
      div_pos (sizeOn_pos hx hy hne) hr⟩
  obtain ⟨s⟩ := Model.initial (m:=m) (f:=f) hr (fun _ hu => hf hu) (op_upper f)
    (div_mul_cancel₀ (sizeOn X f) hr.ne').le
  exact Model.rigidity s

end AffineEmbeddings
