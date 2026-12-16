import TriangularRates.Group
import Mathlib.Data.Real.Archimedean

/-! Evaluation away from the finite list of roots and a two-grid variance transfer. -/
noncomputable section
namespace TriangularRates
open Finset
open scoped Classical

/-- The same evaluation estimate works without a bound on the slopes.
    One only has to remove a short interval about a root. -/
theorem root_bound (a b x y : ℝ) (h : b ≠ 0 → 2*|x-y| ≤ |x - (-a/b)|) :
    |a+b*x| ≤ 2*|a+b*y| ∧ |a+b*y| ≤ 2*|a+b*x| := by
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul,add_zero]
    constructor <;> linarith [abs_nonneg a]
  have h1 := mul_le_mul_of_nonneg_left (h hb) (abs_nonneg b)
  rw [← abs_mul,show b*(x - (-a/b)) = a+b*x by field_simp; ring,
    ← mul_assoc,mul_comm |b|,mul_assoc,← abs_mul] at h1
  have h2 : a + b*x = a+b*y + b*(x-y) := by ring
  have h3 : a + b*y = a+b*x - b*(x-y) := by ring
  have u := abs_add_le (a+b*y) (b*(x-y))
  rw [← h2] at u
  have v := abs_sub (a+b*x) (b*(x-y))
  rw [← h3] at v
  constructor <;> linarith [abs_nonneg (a+b*x)]

variable {ι : Type*} {s : Finset ι} {x y : ι → ℝ}

lemma one_grid (hs : s.Nonempty) (hy : ∀ i ∈ s, ∀ j ∈ s, |y i-y j| < 1/2) :
    (∃ k : ℤ, ∀ i ∈ s, ⌊y i⌋ = k) ∨
    (∃ k : ℤ, ∀ i ∈ s, ⌊y i-1/2⌋ = k) := by
  obtain ⟨i,hi,hm⟩ := s.exists_min_image y hs
  by_cases hx : y i < (⌊y i⌋ : ℝ)+1/2
  · left
    refine ⟨⌊y i⌋,?_⟩
    intro j hj
    refine Int.floor_eq_iff.mpr ⟨(Int.floor_le _).trans (hm j hj),?_⟩
    linarith [lt_of_abs_lt (hy j hj i hi)]
  · right
    refine ⟨⌊y i⌋,?_⟩
    intro j hj
    apply Int.floor_eq_iff.mpr
    constructor
    · linarith [hm j hj]
    · linarith [Int.lt_floor_add_one (y i),lt_of_abs_lt (hy j hj i hi)]

lemma one_fit (hs : s.Nonempty) (hx : ∀ i ∈ s, ∀ j ∈ s, |x i-x j| ≤ 8*|y i-y j|)
    (p : ℝ) : ∃ q : ℝ, ∀ i ∈ s, (x i-q)^2 ≤ 256*(y i-p)^2 := by
  obtain ⟨j,hj,hm⟩ := s.exists_min_image (fun i => |y i-p|) hs
  refine ⟨x j,?_⟩
  intro i hi
  have h2 := abs_sub_le (y i) p (y j)
  rw [abs_sub_comm p (y j)] at h2
  have hz := hm i hi
  change |y j-p| ≤ |y i-p| at hz
  rw [show 256*(y i-p)^2 = (16*(y i-p))^2 by ring,sq_le_sq,abs_mul,
    abs_of_pos (show (0:ℝ) < 16 by norm_num)]
  linarith [hx i hi j hj]

def fit (s : Finset ι) (w x : ι → ℝ) (u : ℝ) (a : ℤ → ℝ) :=
   ∑ i ∈ s, w i * (x i-a ⌊x i-u⌋)^2

/-- The argument is at the level of squared prediction losses, so taking
infima over cell predictors gives the conditional variance inequality. -/
theorem two_grid
    (hx : ∀ i ∈ s, ∀ j ∈ s, |x i-x j| ≤ 8*|y i-y j|)
    (hy : ∀ i ∈ s, ∀ j ∈ s, 2*|y i-y j| ≤ |x i-x j|)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (u : ℝ) (a b : ℤ → ℝ) :
    ∃ c : ℤ → ℝ, fit s w x u c ≤ 256*(fit s w y 0 a + fit s w y (1/2) b) := by
  have hf (k : ℤ) : ∃ q : ℝ, ∀ i ∈ s, ⌊x i-u⌋ = k →
      (x i-q)^2 ≤ 256*((y i-a ⌊y i⌋)^2+(y i-b ⌊y i-1/2⌋)^2) := by
    let A := s.filter fun i => ⌊x i-u⌋ = k
    have ha (i : ι) : i ∈ A ↔ i ∈ s ∧ ⌊x i-u⌋ = k := mem_filter
    by_cases he : A.Nonempty
    · have hh (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A) : |y i-y j| < 1/2 := by
        obtain ⟨hi',ui⟩ := (ha i).mp hi
        obtain ⟨hj',uj⟩ := (ha j).mp hj
        obtain ⟨li,ri⟩ := Int.floor_eq_iff.mp ui
        obtain ⟨lj,rj⟩ := Int.floor_eq_iff.mp uj
        have hd : |x i-x j| < 1 := abs_sub_lt_iff.mpr (by constructor <;> linarith)
        linarith [hy i hi' j hj']
      have gg (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A) : |x i-x j| ≤ 8*|y i-y j| :=
        hx i ((ha i).mp hi).1 j ((ha j).mp hj).1
      rcases one_grid he hh with ⟨j,hj⟩|⟨j,hj⟩
      · obtain ⟨q,hq⟩ := one_fit he gg (a j)
        refine ⟨q,?_⟩
        intro i hi hk
        have hi' := (ha i).mpr ⟨hi,hk⟩
        rw [hj i hi']
        linarith [hq i hi',sq_nonneg (y i-b ⌊y i-1/2⌋)]
      · obtain ⟨q,hq⟩ := one_fit he gg (b j)
        refine ⟨q,?_⟩
        intro i hi hk
        have hi' := (ha i).mpr ⟨hi,hk⟩
        rw [hj i hi']
        linarith [hq i hi',sq_nonneg (y i-a ⌊y i⌋)]
    · exact ⟨0,fun i hi hk => False.elim (he ⟨i,(ha i).mpr ⟨hi,hk⟩⟩)⟩
  choose c hc using hf
  refine ⟨c,?_⟩
  unfold fit
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sub_zero]
  linarith [mul_le_mul_of_nonneg_left (hc ⌊x i-u⌋ i hi rfl) (hw i hi)]

end TriangularRates
