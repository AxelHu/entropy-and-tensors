import WeakEmbeddings

/-!
No project-specific definitions occur in the statements below.
Check at the repository root after building WeakEmbeddings:
  lake env lean -t0 -DwarningAsError=true papers/weak-embeddings/Statement.lean
-/

theorem weak_affine_image_rigidity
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
    (noSegment : ∀ x v : F, v ≠ 0 → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x + t • v ∉ Y)
    (separation :
      let T := fun (u : List J) (z : F) => u.foldr (fun j y => q j + β j • V j y) z
      -- Weak separation, the open set condition, or directly the clustering bound.
      (∃ Z : Finset F, ∃ δ > (0 : ℝ), ∀ u v, T u ≠ T v →
        ∃ z ∈ Z, (u.map β).prod * δ ≤ dist (T u z) (T v z)) ∨
      (∃ O : Set F, IsOpen O ∧ O.Nonempty ∧ (∀ j, ∀ z ∈ O, q j + β j • V j z ∈ O) ∧
        (∀ i j, i ≠ j → ∀ x ∈ O, ∀ y ∈ O, q i + β i • V i x ≠ q j + β j • V j y)) ∨
      (∃ M : ℕ, ∀ s : ℝ, 0 < s → s < 1 → ∀ x : F, ∃ L : Finset (List J), L.card ≤ M ∧
        ∀ u : List J, (u.map β).prod ≤ s → s < (u.dropLast.map β).prod →
          ∀ y ∈ Y, dist (T u y) x ≤ s → ∃ v ∈ L, T u = T v))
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
  letI : Nontrivial F := ⟨⟨_,_,hxy⟩⟩
  let T := fun (u : List J) (z : F) => u.foldr (fun j y => q j + β j • V j y) z
  have ht (u) : (AffineEmbeddings.word ψ u).act = T u :=
    funext (WeakEmbeddings.act_fold ψ u)
  have hc : WeakEmbeddings.Clusters ψ Y := by
    rcases separation with ⟨Z,δ,hd,h⟩|ho|⟨M,h⟩
    · apply WeakEmbeddings.WeakSeparation.clusters _ aY
      apply WeakEmbeddings.raw_tests (Z:=Z) hd
      intro u v
      rw [ht,ht,AffineEmbeddings.word_prod]
      exact h u v
    · exact WeakEmbeddings.OpenCondition.clusters ho aY
    · apply WeakEmbeddings.raw_clusters (M:=M)
      intro s hs hl z
      obtain ⟨L,hL,h'⟩ := h s hs hl z
      refine ⟨L,hL,?_⟩
      intro u
      simp only [ht,AffineEmbeddings.word_prod]
      exact h' u
  have hf : Set.MapsTo (AffineEmbeddings.ev (L,b)) X Y := fun x hx => fits x hx
  obtain ⟨n,hn,v,hv,he⟩ := WeakEmbeddings.affine_image aX aY hc noSegment hf hx hy hxy i
  rw [AffineEmbeddings.word_prod] at he
  exact ⟨⟨n,hn,v,hv,he⟩,WeakEmbeddings.log_cone aX aY hc noSegment hf hx hy hxy i⟩

#print axioms weak_affine_image_rigidity
/-- The reverse implication needs no weak separation and no assumptions about the target
other than the existence of a segment. The source dimension is one. -/
theorem segment_counterexample
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]
    (β : J → ℝ) (hβ : ∀ j, 0 < β j) (Y : Set F)
    (seg : ∃ x v : F, v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • v ∈ Y) :
    ∃ (α : Bool → ℝ) (U : Bool → ℝ ≃ₗᵢ[ℝ] ℝ) (p : Bool → ℝ)
      (X : Set ℝ) (L : ℝ →L[ℝ] F) (b : F),
      (∀ i, 0 < α i ∧ α i < 1) ∧ IsCompact X ∧
      (∀ x, x ∈ X ↔ ∃ i, ∃ y ∈ X, p i + α i • U i y = x) ∧
      (∀ x ∈ X, b + L x ∈ Y) ∧ (∃ x ∈ X, ∃ y ∈ X, b + L x ≠ b + L y) ∧
      (∀ n : ℕ, 0 < n → ∀ v : List J, (α false)^n ≠ (v.map β).prod) := by
  obtain ⟨x,v,hv,hs⟩ := seg
  have hn : ¬ WeakEmbeddings.NoSegment Y := by
    intro h
    obtain ⟨t,ht,ht',he⟩ := h x v hv
    exact he (hs _ ht ht')
  let ψ : J → AffineEmbeddings.Sim F := fun j => ⟨β j,hβ j,1,0⟩
  obtain ⟨φ,X,f,hX,hf,hxy,he⟩ := WeakEmbeddings.segment_obstruction hn ψ
  refine ⟨fun i => (φ i).r,fun i => (φ i).U,fun i => (φ i).b,X,f.1,f.2,
    fun i => ⟨(φ i).pos,hX.lt i⟩,hX.cp,?_,fun _ hx => hf hx,hxy,?_⟩
  · intro x
    refine ⟨hX.cover _,?_⟩
    rintro ⟨i,y,hy,rfl⟩
    exact hX.maps i hy
  · intro n h v
    specialize he n h v
    rw [AffineEmbeddings.word_prod] at he
    exact he

#print axioms segment_counterexample
