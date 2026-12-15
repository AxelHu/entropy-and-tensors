import AffineEmbeddings

/-!
No project-specific definitions occur in the statement below.
Check at the repository root after building AffineEmbeddings:
  lake env lean -t0 -DwarningAsError=true papers/affine-embeddings/Statement.lean
-/

theorem affine_image_rigidity
    {E F I J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype I] [Fintype J]
    (α : I → ℝ) (U : I → E ≃ₗᵢ[ℝ] E) (p : I → E)
    (β : J → ℝ) (V : J → F ≃ₗᵢ[ℝ] F) (q : J → F)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (hβ : ∀ j, 0 < β j ∧ β j < 1)
    (X : Set E) (Y : Set F) (hX : IsCompact X) (hY : IsCompact Y)
    (src : ∀ x, x ∈ X ↔ ∃ i, ∃ y ∈ X, p i + α i • U i y = x)
    (dst : ∀ x, x ∈ Y ↔ ∃ j, ∃ y ∈ Y, q j + β j • V j y = x)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ Y, ∀ y ∈ Y,
      q i + β i • V i x ≠ q j + β j • V j y)
    (L : E →L[ℝ] F) (b : F)
    (fits : ∀ x ∈ X, b + L x ∈ Y)
    (nonconstant : ∃ x ∈ X, ∃ y ∈ X, b + L x ≠ b + L y) :
    ∀ i, (∃ n : ℕ, 0 < n ∧ ∃ v : List J, v ≠ [] ∧ (α i)^n = (v.map β).prod) ∧
      (∃ w : J → ℚ, (∀ j, 0 ≤ w j) ∧
        ∑ j, (w j:ℝ) * Real.log (β j) = Real.log (α i)) := by
  intro i
  obtain ⟨x,hx,y,hy,hxy⟩ := nonconstant
  let φ : I → AffineEmbeddings.Sim E := fun i => ⟨α i,(hα i).1,U i,p i⟩
  let ψ : J → AffineEmbeddings.Sim F := fun j => ⟨β j,(hβ j).1,V j,q j⟩
  have aX : AffineEmbeddings.Attr φ X :=
    ⟨hX,⟨x,hx⟩,fun i => (hα i).2,fun i y hy => (src _).mpr ⟨i,y,hy,rfl⟩,
      fun x hx => (src x).mp hx⟩
  have aY : AffineEmbeddings.Attr ψ Y :=
    ⟨hY,⟨_,fits x hx⟩,fun j => (hβ j).2,fun j y hy => (dst _).mpr ⟨j,y,hy,rfl⟩,
      fun x hx => (dst x).mp hx⟩
  have hf : Set.MapsTo (AffineEmbeddings.ev (L,b)) X Y := fun x hx => fits x hx
  obtain ⟨n,hn,v,hv,he⟩ := AffineEmbeddings.affine_image aX aY sep hf hx hy hxy i
  rw [AffineEmbeddings.word_prod] at he
  exact ⟨⟨n,hn,v,hv,he⟩,AffineEmbeddings.log_cone aX aY sep hf hx hy hxy i⟩

#print axioms affine_image_rigidity
