import FixedSlices.PackNear

/-! Choosing one representative of each cell, with a sublinear side label. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]


lemma transversal {α β : Type*} [DecidableEq β] (f : α → β) (s : Finset α) :
    ∃ t : Finset α, t ⊆ s ∧ Set.InjOn f ↑t ∧ ∀ x ∈ s, ∃ y ∈ t, f y = f x := by
  let z := s.image f
  have he (b : z) : ∃ x ∈ s, f x = b := mem_image.mp b.2
  choose g hg hf using he
  refine ⟨univ.image g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hg a
  · intro x hx y hy e
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact congrArg g (Subtype.ext ((hf a).symm.trans (e.trans (hf b))))
  · intro x hx
    let b : z := ⟨f x,mem_image_of_mem f hx⟩
    exact ⟨g b,mem_image_of_mem _ (mem_univ b),hf b⟩

namespace Paint
variable (D : SIFS A E) (m : ℕ) {n : ℕ}

abbrev Code (A E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m n : ℕ) :=
  (A → Fin (n+1)) × Hue E m

def key (x : W A n) : Code A E m n := (counts x,color m (D.P x))

lemma equal {x y : W A n} (h : key D m x = key D m y) : D.L x = D.L y :=
  D.L_read _ _ (Prod.mk.inj h).1

lemma far {x y : W A n} (h : key D m x = key D m y) (hc : D.Q x ≠ D.Q y) :
    (m:ℝ) < ‖D.P x - D.P y‖ := color_far (Prod.mk.inj h).2 hc

lemma cheap (A E : Type*) [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (Code A E m n)) < δ*n := by
  filter_upwards [log_small (Fintype.card A) (half_pos h),
    small_fixed (Real.log (Fintype.card (Hue E m))) (half_pos h)] with n h₁ h₂
  unfold Code
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  linarith

def choose (c : Code A E m n) :=
  (transversal D.Q (univ.filter (fun x => key D m x = c))).choose

lemma chosen (c : Code A E m n) : (∀ x ∈ choose D m c, key D m x = c) ∧
    Set.InjOn D.Q (↑(choose D m c) : Set (W A n)) ∧
    ∀ x : W A n, key D m x = c → ∃ y ∈ choose D m c, D.Q y = D.Q x := by
  obtain ⟨hs,hi,hh⟩ := (transversal D.Q (univ.filter (fun x => key D m x = c))).choose_spec
  exact ⟨fun _ hx => (mem_filter.mp (hs hx)).2,hi,
    fun x hx => hh x (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

end Paint
end FixedSlices
