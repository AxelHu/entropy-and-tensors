import SimilarityDimension.System
import DiagonalDimension.Box

/-! Euclidean coordinates and entropy bounds independent of the choice of orthogonal frame. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω K : Type*} [Fintype Ω]

abbrev Axes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Fin (finrank ℝ E)
abbrev Label (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Axes E → ℤ

def coord (x : E) (i : Axes E) := inner ℝ (stdOrthonormalBasis ℝ E i) x

def bucket (x : E) : Label E := tag (coord x)
def cellAt (r : ℝ) (x : E) := bucket (r⁻¹ • x)

lemma coord_bound (x : E) (i : Axes E) : |coord x i| ≤ ‖x‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [OrthonormalBasis.norm_eq_one,one_mul]

lemma coord_sub (x y : E) (i : Axes E) : coord (x-y) i = coord x i - coord y i :=
  inner_sub_right _ _ _

lemma norm_le_coord (x : E) {B : ℝ} (h : ∀ i, |coord x i| ≤ B) :
    ‖x‖ ≤ finrank ℝ E * B := by
  let b := stdOrthonormalBasis ℝ E
  rw [←b.sum_repr x]
  refine (norm_sum_le _ _).trans ?_
  have hw (i : Axes E) : ‖b.repr x i • b i‖ ≤ B := by
    rw [b.repr_apply_apply,norm_smul,Real.norm_eq_abs,b.norm_eq_one, mul_one]
    exact h i
  simpa using sum_le_sum (s := univ) (fun i _ => hw i)

lemma bucket_bound {x y : E} (h : bucket x = bucket y) : ‖x-y‖ ≤ (finrank ℝ E:ℝ) := by
  refine (norm_le_coord _ (B := 1) ?_).trans_eq (mul_one _)
  intro i
  rw [coord_sub,abs_le]
  have he : ⌊coord x i⌋ = ⌊coord y i⌋ := congrFun h i
  constructor <;> linarith [Int.floor_le (coord x i), Int.floor_le (coord y i),
    Int.lt_floor_add_one (coord x i),Int.lt_floor_add_one (coord y i),congrArg (Int.cast (R:=ℝ)) he]

lemma cell_bound {x y : E} {r : ℝ} (hr : 0 < r) (h : cellAt r x = cellAt r y) :
    ‖x-y‖ ≤ r * (finrank ℝ E:ℝ) := by
  have hh := bucket_bound h
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr] at hh
  exact hh

def cellFee (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℕ) :=
  fee (Axes E) (2*R+1)

omit [FiniteDimensional ℝ E] in
lemma cellFee_nn (R : ℕ) : 0 ≤ cellFee E R := by
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*R+1 by omega)))

theorem reading_fee (μ : Law Ω) (k : Ω → K) (f : Ω → E) {R : ℕ}
    (h : ∀ x y, k y = k x → ‖f y - f x‖ ≤ R) :
    CE μ k (fun x => bucket (f x)) ≤ cellFee E R := by
  refine close_fee μ k (fun x => coord (f x)) (n := R) fun x y _ _ e i => ?_
  rw [←coord_sub]
  exact (coord_bound _ _).trans (h x y e)


end SimilarityDimension
