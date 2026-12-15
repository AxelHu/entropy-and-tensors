import SimilarityOverlap.Averaging

/-! Convert lists of bounded cardinality with separated alternatives to schedules of tests. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

def retained (t : ℝ) (i L : ℕ) (x : Ω) :=
  ((cell (T.key i) x).filter (fun y => ¬T.tail t i L y)).image (T.key (i+L))

lemma retained_iff (t : ℝ) (i L : ℕ) (x y : Ω) :
    T.key (i+L) y ∈ T.retained t i L x ↔ T.key i y = T.key i x ∧ ¬T.tail t i L y := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    obtain ⟨hp,ht⟩ := mem_filter.mp hz
    exact ⟨(T.refines i (i+L) (Nat.le_add_right _ _) _ _ he.symm).trans (mem_cell.mp hp),
      fun hh => ht ((T.tail_eq he).mpr hh)⟩
  intro h
  exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_cell.mpr h.1,h.2⟩,rfl⟩

lemma retained_card (t : ℝ) (i L : ℕ) (x : Ω) :
    ((T.retained t i L x).card : ℝ) ≤ Real.exp (16*t*L) := by
  let ν := T.cond i x
  let v := T.key (i+L)
  let S := T.retained t i L x
  have sub : S ⊆ univ.image v := image_mono _ (subset_univ _)
  have hh : ∀ z ∈ S, Real.exp (-(16*t*L)) ≤ prob ν v z := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,ht⟩ := mem_filter.mp hy
    have hl : Real.exp (-(16*t*L)) ≤ T.share i (i+L) y := le_of_not_gt ht
    rw [share,T.stable (mem_cell.mp hp)] at hl
    exact hl
  have hx := (sum_le_sum hh).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => prob_ge _ _ _))
  rw [sum_const,nsmul_eq_mul,prob_sum,Real.exp_neg,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hx
  exact hx

/-- The input is a separation test for every short list, with
no probabilities of encountering the listed classes specified. -/
def ListTests (O : Ω → Z) (R : Ω → Ω → Prop) (t : ℝ) (i L : ℕ) (x : Ω) : Prop :=
  ∀ B : Finset K, (B.card : ℝ) ≤ Real.exp (16*t*L) →
    B ⊆ (cell (T.key i) x).image (T.key (i+L)) →
    ∃ test : K → Z → Prop,
      (∀ y, T.key (i+L) y ∈ B → 1/2 ≤
        T.chance (i+L) y (fun w => test (T.key (i+L) y) (O w))) ∧
      ∀ y z, T.key (i+L) y ∈ B → T.key (i+L) z ∈ B →
        T.key (i+1) y ≠ T.key (i+1) z → ¬ R y z →
        T.chance (i+L) z (fun w => test (T.key (i+L) y) (O w)) ≤ Real.exp (-(32*t*L))

theorem tests_of_lists {O : Ω → Z} {R : Ω → Ω → Prop} {t : ℝ} {i L : ℕ} {x : Ω}
    (h : T.ListTests O R t i L x) : Nonempty (T.Tests O R t i L x) := by
  obtain ⟨test,ht,hf⟩ := h (T.retained t i L x) (T.retained_card t i L x)
    (image_mono _ (filter_subset _ _))
  have keep (y) (hy : T.home t i L x y) : T.key (i+L) y ∈ T.retained t i L x :=
    (T.retained_iff _ _ _ _ _).mpr ⟨T.refines _ _ (Nat.le_succ _) _ _ hy.1,hy.2⟩
  exact ⟨⟨fun y => test (T.key (i+L) y),fun y z h => congrArg test h,
    fun y hy => ht y (keep y hy),fun y z hy hz hh =>
      hf y z (keep y hy) ((T.retained_iff _ _ _ _ _).mpr ⟨hz,hh.2⟩)
        (fun hu => hh.1 (hu.symm.trans hy.1))⟩⟩

end Tree

end SimilarityOverlap
