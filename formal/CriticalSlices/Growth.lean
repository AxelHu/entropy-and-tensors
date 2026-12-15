import CriticalSlices.Pairs

/-! Thick tubes in transverse directions force multiplicative local growth. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {B : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {R C M m : ℝ} {T L S : Submodule ℝ E} {f : B → E}

lemma grow_tube (h : Crowd.{v,u} E R C) (hC : 0 < C)
    (hs : ∀ x y, x ≠ y → 1 < ‖f x - f y‖)
    {r t : ℝ} (ha : ∀ x, ‖shadow L x‖ ≤ 2*r → ‖shadow T x‖ ≤ 2*t → ‖x‖ ≤ R)
    {a b : Finset B} {x : B} (hm : 0 ≤ m)
    (hA : M ≤ ((tube f L r a x).card:ℝ))
    (hB : ∀ y ∈ a, m ≤ ((tube f T t b y).card:ℝ)) :
    M/C*m ≤ ((tube f (T ⊔ L) (t+r) b x).card:ℝ) := by
  let u := tube f L r a x
  let v := tube f (T ⊔ L) (t+r) b x
  let P (y z : B) := ‖shadow T (f z-f y)‖ ≤ t
  have hg : ∀ y ∈ u, m ≤ ((v.filter (P y)).card:ℝ) := by
    intro y hy
    apply (hB y (mem_filter.mp hy).1).trans
    refine Nat.cast_le.mpr (card_le_card fun z hz => mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp hz).1,?_⟩,(mem_filter.mp hz).2⟩)
    rw [show f z - f x = (f z - f y)+(f y-f x) by abel,map_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((shadow_mono le_sup_left _).trans (mem_filter.mp hz).2)
      ((shadow_mono le_sup_right _).trans (mem_filter.mp hy).2))
  have hh := pair_bound P hg (fun z _ =>
    intersect_tubes h hC.le hs ha u x z (fun y hy => (mem_filter.mp hy).2))
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hC).mpr ((mul_le_mul_of_nonneg_right hA hm).trans hh)

def Frames {ι : Type*} (S : Submodule ℝ E) (L : ι → Submodule ℝ E) (r R : ℝ) :=
  ∀ T : Submodule ℝ E, T < S → ∃ i, L i ≤ S ∧ finrank ℝ (T ⊔ L i : Submodule ℝ E) = finrank ℝ T + 1 ∧
    ∀ x, ‖shadow (L i) x‖ ≤ 2*r → ‖shadow T x‖ ≤ 2*((finrank ℝ T:ℝ)*r) → ‖x‖ ≤ R

end FixedSlices
