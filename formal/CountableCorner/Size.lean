import CountableCorner.Stops
import CountableCorner.FiniteBad
import CountableCorner.Point

/-! Countable presentations, countable generators, and the first
uncountable relation bound. All cards are ordinary ZFC cardinals. -/
namespace CountableCorner
open LayerCriterion Cardinal Submodule
noncomputable section
universe u
variable {R X : Type u} [CommRing R] [AddCommGroup X] [Module R X]

def Size (U : Submodule R X) (κ : Cardinal.{u}) : Prop :=
  ∃ s : Set X, #s ≤ κ ∧ span R s = U

def Test (R : Type u) [CommRing R] (κ : Cardinal.{u}) : Prop :=
  ∀ X : Type u, ∀ [AddCommGroup X] [Module R X] [Module.Free R X],
    Size (⊤ : Submodule R X) ℵ₀ → ∀ U : Submodule R X, Size U κ →
      SplitImage (fun _ : Bool => U.mkQ)

lemma size_of_countable (s : Set X) (h : s.Countable) : Size (span R s) ℵ₀ :=
  ⟨s,mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr h),rfl⟩

lemma size_range (I : Type*) [Countable I] (x : I → X) : Size (span R (Set.range x)) ℵ₀ :=
  size_of_countable _ (Set.countable_range _)

lemma size_top [Module.Finite R X] : Size (⊤ : Submodule R X) ℵ₀ := by
  obtain ⟨s,h,e⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := X))
  rw [←e]
  exact size_of_countable _ h.countable

lemma free_size (I : Type) [Countable I] : Size (⊤ : Submodule R (I →₀ R)) ℵ₀ := by
  have k := (Finsupp.basisSingleOne : Module.Basis I R (I →₀ R)).span_eq
  rw [←k]
  exact size_range _ _

omit [AddCommGroup X] in
lemma grid_size (v : Gap.S → X) : #(Set.range v) ≤ ℵ₁ := by
  apply Cardinal.lift_le_aleph_one.{u,0}.mp
  have h := Cardinal.mk_range_le_lift (f := v)
  rw [Gap.size] at h
  simpa using h

lemma axes_size (x y : Gap.S → R) : Size (axes x y) ℵ₁ := by
  refine ⟨_,?_,rfl⟩
  apply le_trans (mk_union_le _ _)
  exact (add_le_add (grid_size _) (grid_size _)).trans
    (Cardinal.add_eq_self aleph0_lt_aleph_one.le).le

lemma axis_size {I J : Type*} [Countable I] [Countable J] (x : I → R) (y : J → R) :
    Size (Submodule.prod (Ideal.span (Set.range x)) (Ideal.span (Set.range y))) ℵ₀ := by
  let s := Set.range (fun i => (x i,(0:R))) ∪ Set.range (fun i => ((0:R),y i))
  have q : s.Countable := (Set.countable_range _).union (Set.countable_range _)
  suffices span R s = Submodule.prod (Ideal.span (Set.range x)) (Ideal.span (Set.range y)) by
    rw [←this];exact size_of_countable _ q
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨Ideal.subset_span (Set.mem_range_self i),Ideal.zero_mem _⟩
    exact ⟨Ideal.zero_mem _,Ideal.subset_span (Set.mem_range_self j)⟩
  have l : Ideal.span (Set.range x) ≤ (span R s).comap (LinearMap.inl R R R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩;exact subset_span (.inl (Set.mem_range_self i))
  have r : Ideal.span (Set.range y) ≤ (span R s).comap (LinearMap.inr R R R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩;exact subset_span (.inr (Set.mem_range_self j))
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  have t : (a,(0:R)) ∈ span R s := l ha
  have v : ((0:R),b) ∈ span R s := r hb
  simpa using (span R s).add_mem t v

lemma point_size (a : R) (e : ℕ → R) : Size (loci a e) ℵ₀ := by
  simpa [loci, Set.range_const] using
    axis_size (fun _ : Unit => a) (fun i => 1-e i)

lemma box_size (a b : R) : Size (Box.box a b) ℵ₀ := by
  simpa [Box.box,Box.left,Set.range_const] using
    axis_size (fun _ : Unit => a) (fun _ : Unit => b)

end
end CountableCorner
