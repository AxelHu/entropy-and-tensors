import WeakEmbeddings.Binary
import AffineEmbeddings.Block
import AffineEmbeddings.Clearing

/-! The weak separation theorem and its nonnegative logarithmic form. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {A B : Type*} {φ : B → Sim E} {ψ : A → Sim F}
    {X : Set E} {Y : Set F} {f : Emb E F} {x y z : E}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Fintype A] [Fintype B]

/-- Even a singular affine map suffices, provided it is nonconstant on the source attractor.
No separation of the source or arithmetic hypothesis on the target ratios is assumed. -/
theorem affine_image (hX : Attr φ X) (hY : Attr ψ Y) (hc : Clusters ψ Y) (hs : NoSegment Y)
    (hf : Set.MapsTo (ev f) X Y) (hx : x ∈ X) (hy : y ∈ X) (hne : ev f x ≠ ev f y) (i : B) :
    ∃ n : ℕ, 0 < n ∧ ∃ v : List A, v ≠ [] ∧ (φ i).r^n = (word ψ v).r := by
  obtain ⟨z,hz,hfix⟩ := Sim.fixed (hX.lt i) hX.cp hX.ne (hX.maps i)
  obtain ⟨u,hu,hne'⟩ : ∃ u ∈ X, ev f u ≠ ev f z := by
    by_cases hh : ev f x = ev f z
    · exact ⟨y,hy,fun he => hne (hh.trans he.symm)⟩
    exact ⟨x,hx,hh⟩
  obtain ⟨w,hw⟩ := hX.orbit_witness hu hz hne'
  obtain ⟨b,M,hb,hM,hb'⟩ := hY.ratios
  obtain ⟨D,hD,hbound⟩ := hX.bds
  apply RationalCone.hit (I:=univ) _ (φ i).pos (hX.lt i)
  apply RationalCone.direction (b:=Real.log (word φ w).r)
  intro N
  obtain ⟨n,hn,hr,ϕ,Z,hZ,hattr,hα,z₀,h₀,z₁,h₁,hne''⟩ :=
    binary_block hX.cp hz (hX.lt i) hb (hX.maps i) (hX.maps_word w)
      hfix hw (zero_lt_one.trans_le hD) hbound N
  obtain ⟨p,hp,v,he⟩ := binary hattr hα hY hc hs hr hM hb' (hf.mono_left hZ) h₀ h₁ hne''
  exact ⟨n,hn,RationalCone.exp_power (φ i).pos (word φ w).pos hp he⟩

/-- Logarithmic formulation, with nonnegative rational coefficients for every source map. -/
theorem log_cone (hX : Attr φ X) (hY : Attr ψ Y) (hc : Clusters ψ Y) (hs : NoSegment Y)
    (hf : Set.MapsTo (ev f) X Y) (hx : x ∈ X) (hy : y ∈ X) (hne : ev f x ≠ ev f y) (i : B) :
    ∃ c : A → ℚ, (∀ j, 0 ≤ c j) ∧
      ∑ j, (c j:ℝ) * Real.log (ψ j).r = Real.log (φ i).r := by
  obtain ⟨n,hn,v,_,he⟩ := affine_image hX hY hc hs hf hx hy hne i
  refine ⟨fun j => (n:ℚ)⁻¹*(v.count j:ℚ),fun j => by positivity,?_⟩
  change RationalCone.value (RationalCone.logs ψ) univ
    (fun j => (n:ℚ)⁻¹*(v.count j:ℚ)) = _
  rw [RationalCone.scale,RationalCone.count_log,← he,Real.log_pow,Rat.cast_inv,
    Rat.cast_natCast,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]


end WeakEmbeddings
