import ProductFlags.VectorTransform

/-! The linear jump lemma; no separability, ambient dimension or commutativity is needed. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

open Module
variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]

theorem product_finite (A B : Submodule K D) [FiniteDimensional K A]
    [FiniteDimensional K B] : FiniteDimensional K ↥(A * B) :=
  Module.Finite.of_fg <| (Module.Finite.iff_fg.mp ‹FiniteDimensional K A›).mul
    (Module.Finite.iff_fg.mp ‹FiniteDimensional K B›)

private theorem on_vectors {U V H J : Submodule K D} [FiniteDimensional K J]
    (hh : H ≤ J) (hu : U ≤ J) (hv : V ≤ J) (h : (1 : D) ∉ H) (hs : U ≤ H ∨ V ≤ H)
    (hm : ∀ u ∈ U, ∀ v ∈ V, u*v ∈ H) :
    finrank K U + finrank K V ≤ finrank K J := by
  haveI := Submodule.finiteDimensional_of_le hh
  haveI := Submodule.finiteDimensional_of_le hu
  haveI := Submodule.finiteDimensional_of_le hv
  rcases hs with h₁|h₂
  · have e := avoid_vectors U (H ⊓ V) H h h₁ inf_le_left
      (Submodule.mul_le.mpr (fun u e₁ v e₂ => hm u e₁ v e₂.2))
    have := Submodule.finrank_mono (sup_le hh hv)
    have := Submodule.finrank_sup_add_finrank_inf_eq H V
    omega
  · have e := avoid_vectors (H ⊓ U) V H h inf_le_left h₂
      (Submodule.mul_le.mpr (fun u e₁ v e₂ => hm u e₁.2 v e₂))
    have := Submodule.finrank_mono (sup_le hh hu)
    have := Submodule.finrank_sup_add_finrank_inf_eq H U
    omega

theorem vector_jump {A B X Y : Submodule K D} [FiniteDimensional K X] [FiniteDimensional K Y]
    (ha : A ≤ X) (hb : B ≤ Y) (hp : A * B ≠ X * Y) :
    finrank K A + finrank K B ≤ finrank K ↥(X * Y) := by
  haveI := product_finite X Y
  have hh : A * B ≤ X * Y := Submodule.mul_le.mpr fun _ eu _ ev =>
    Submodule.mul_mem_mul (ha eu) (hb ev)
  have h : ∃ x ∈ X, ∃ y ∈ Y, x * y ∉ A * B ∧
      ((∀ b ∈ B, x*b ∈ A*B) ∨ ∀ a ∈ A, a*y ∈ A*B) := by
    apply Classical.byContradiction
    intro hn
    refine hp (le_antisymm hh (Submodule.mul_le.mpr ?_))
    intro x hx y hy
    by_contra hxy
    refine hn ⟨x,hx,y,hy,hxy,Or.inl ?_⟩
    intro b eb
    exact Classical.byContradiction fun hxb => hn
      ⟨x,hx,b,hb eb,hxb,Or.inr (fun _ ea => Submodule.mul_mem_mul ea eb)⟩
  obtain ⟨x,hx,y,hy,hxy,he⟩ := h
  have nx : x ≠ 0 := by intro e; apply hxy; rw [e,zero_mul]; exact Submodule.zero_mem _
  have ny : y ≠ 0 := by intro e; apply hxy; rw [e,mul_zero]; exact Submodule.zero_mem _
  let L := LinearMap.mulLeft K x⁻¹
  let R := LinearMap.mulRight K y⁻¹
  let F := L.comp R
  have hl : Function.Injective L := fun _ _ => mul_left_cancel₀ (inv_ne_zero nx)
  have hr : Function.Injective R := fun _ _ => mul_right_cancel₀ (inv_ne_zero ny)
  have hf : Function.Injective F := hl.comp hr
  have rua (u : D) : F (u*y) = L u := by simp [F, R, ny]
  have rvb (v : D) : F (x*v) = R v := by simp [F,R,L,nx,mul_assoc]
  rw [← image_rank L hl A, ← image_rank R hr B, ← image_rank F hf (X*Y)]
  refine on_vectors (H := (A*B).map F) (Submodule.map_mono hh) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨u,eu,rfl⟩
    exact ⟨u*y,Submodule.mul_mem_mul (ha eu) hy,rua u⟩
  · rintro _ ⟨v,ev,rfl⟩
    exact ⟨x*v,Submodule.mul_mem_mul hx (hb ev),rvb v⟩
  · rintro ⟨z,ez,hz⟩
    have e : z = x*y := hf (hz.trans (by rw [rua]; simp [L,nx]))
    exact hxy (e ▸ ez)
  · rcases he with e|e
    · right
      rintro _ ⟨v,ev,rfl⟩
      exact ⟨x*v,e v ev,rvb v⟩
    · left
      rintro _ ⟨u,eu,rfl⟩
      exact ⟨u*y,e u eu,rua u⟩
  · rintro _ ⟨u,eu,rfl⟩ _ ⟨v,ev,rfl⟩
    exact ⟨u*v,Submodule.mul_mem_mul eu ev,by simp [F,L,R,mul_assoc]⟩

end ProductFlags
