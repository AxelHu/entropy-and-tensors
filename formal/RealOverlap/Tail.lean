import RealOverlap.Odds

/-! Cumulative masses with both endpoint conventions and their side profiles. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

/-- Left of a cut; the Boolean specifies inclusion of the endpoint. -/
def before (b : Bool) (x a : ℝ) : Prop := x < a ∨ (x = a ∧ b = true)

@[simp] lemma before_true {x a : ℝ} : before true x a ↔ x ≤ a := by
  simp [before, le_iff_lt_or_eq]

@[simp] lemma before_false {x a : ℝ} : before false x a ↔ x < a := by simp [before]

def cdf (X : Ω → ℝ) (b : Bool) (a : ℝ) : ℝ :=
  μ.mass (univ.filter fun x => before b (X x) a)

lemma cdf_nn (X : Ω → ℝ) (b : Bool) (a : ℝ) : 0 ≤ cdf μ X b a :=
  μ.mass_nn _

lemma cdf_le (X : Ω → ℝ) (b : Bool) (a : ℝ) : cdf μ X b a ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => μ.nn x).trans μ.total.le

lemma cdf_reflect (X : Ω → ℝ) (b : Bool) (a : ℝ) :
    cdf μ (fun x => -X x) (!b) (-a) = 1 - cdf μ X b a := by
  rw [eq_sub_iff_add_eq, cdf, cdf, mass, mass, sum_filter, sum_filter,
    ← sum_add_distrib, ← μ.total]
  refine sum_congr rfl fun x _ => ?_
  cases b <;> simp <;> split <;> split <;> simp_all <;> linarith

lemma cdf_ge (X : Ω → ℝ) (b : Bool) (a : ℝ) (x : Ω)
    (h : before b (X x) a) : μ.p x ≤ cdf μ X b a :=
  single_le_sum (fun y _ => μ.nn y) (mem_filter.mpr ⟨mem_univ x,h⟩)

def profile (X : Ω → ℝ) (b : Bool) (x : Ω) (u : ℝ) : ℝ :=
  if before b 0 u then rootOdds (cdf μ X b (X x + u)) else 0

def tail (X : Ω → ℝ) (b : Bool) (u : ℝ) : ℝ :=
  if before b 0 u then ∑ x, μ.p x * (1 - cdf μ X b (X x + u)) else 0

lemma profile_nn (X : Ω → ℝ) (b : Bool) (x : Ω) (u : ℝ) :
    0 ≤ profile μ X b x u := by
  unfold profile
  split
  · exact rootOdds_nn _
  · exact le_rfl

lemma tail_nn (X : Ω → ℝ) (b : Bool) (u : ℝ) :
    0 ≤ tail μ X b u := by
  unfold tail
  split
  · exact sum_nonneg fun x _ => mul_nonneg (μ.nn x) (sub_nonneg.mpr (cdf_le μ X b _))
  · exact le_rfl

lemma profile_sum (X : Ω → ℝ) (b : Bool) (u : ℝ) :
    ∑ x, μ.p x * profile μ X b x u ≤ 3 * √(2 * tail μ X b u) := by
  by_cases hu : before b 0 u
  · simp only [profile, tail, if_pos hu]
    refine odds_bound μ X _ (fun x => ?_) (fun x => cdf_le μ X b _)
    apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => μ.nn y)
    intro y hy
    obtain ⟨hu', hxy⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hu',?_⟩
    cases b <;> simp at hu ⊢ <;> linarith
  · simp [profile, tail, hu]

end RealOverlap
