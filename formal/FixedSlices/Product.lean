import FixedSlices.Concatenate

/-! A single grid-entropy fee, uniform over ambient words of arbitrary lengths. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable (D : SIFS A E) (V : Submodule ℝ E)

def center (x : List A) := (D.rat x)⁻¹ • D.trn x
def view (x : List A) := bucket (shadow V (center D x))

omit [FiniteDimensional ℝ E] in
lemma center_append (x y : List A) :
    center D (x++y) = (D.rat y)⁻¹ • center D x + D.rot x (center D y) := by
  rw [center,D.rat_append,D.trn_append,smul_add,mul_inv_rev,←smul_smul,←smul_smul,
    inv_smul_smul₀ (rat_pos D _).ne',center,center,map_smul]

omit [FiniteDimensional ℝ E] in
lemma stable_list (h : D.Stable V) (x : List A) : turn V (D.rot x) = V := by
  induction x with
  | nil => exact turn_one _
  | cons a x ih => rw [SIFS.rot,turn_mul,D.one_turn V h a,ih]

lemma front (x y : List A) :
    ‖shadow V (center D x) - D.rat y • shadow V (center D (x++y))‖ ≤ D.radius := by
  rw [←map_smul,←map_sub]
  refine (shadow_bound _ _).trans ?_
  rw [center_append,smul_add,smul_inv_smul₀ (rat_pos D y).ne',sub_add_cancel_left,
    norm_neg,←map_smul,center,smul_inv_smul₀ (rat_pos D y).ne',LinearIsometryEquiv.norm_map]
  exact (D.trn_cap y).trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (rat_pos D y).le))

lemma back (h : D.Stable V) (x y z : List A) (hy : D.rat y = D.rat z) :
    ‖shadow V (center D (x++y)) - shadow V (center D (x++z))‖ =
    ‖shadow V (center D y) - shadow V (center D z)‖ := by
  rw [←map_sub,←map_sub,center_append,center_append,hy,add_sub_add_left_eq_sub,←map_sub,
    turn_shadow,stable_list D V h,LinearIsometryEquiv.norm_map]

lemma front_bound (x y u v : List A) (h : D.rat y = D.rat v)
    (e : view D V (x++y) = view D V (u++v)) :
    ‖shadow V (center D x) - shadow V (center D u)‖ ≤ ((finrank ℝ E + 2*D.radius : ℕ):ℝ) := by
  have hm : ‖D.rat y • shadow V (center D (x++y)) -
      D.rat v • shadow V (center D (u++v))‖ ≤ finrank ℝ E := by
    rw [h,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (rat_pos D v)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rat_le D v)).trans (bucket_bound e)
  have h₁ := dist_triangle (shadow V (center D x))
    (D.rat y • shadow V (center D (x++y))) (shadow V (center D u))
  have h₂ := dist_triangle (D.rat y • shadow V (center D (x++y)))
    (D.rat v • shadow V (center D (u++v))) (shadow V (center D u))
  simp only [dist_eq_norm] at h₁ h₂
  rw [norm_sub_rev (D.rat v • shadow V (center D (u++v)))] at h₂
  push_cast
  linarith [front D V x y,front D V u v]

end FixedSlices
