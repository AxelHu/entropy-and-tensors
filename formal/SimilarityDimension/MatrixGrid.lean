import SimilarityDimension.BlockCode

/-! Measured coordinates of the moving displacement and the moving rotation rows. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

abbrev Entries (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Option (Axes E) × Axes E

def inspectAt (p : Param E) : Option (Axes E) → E
  | none => p.1
  | some j => p.2 (stdOrthonormalBasis ℝ E j)

def row (V : Submodule ℝ E) (i : Entries E) : Param E →ₗ[ℝ] ℝ where
  toFun p := coord (V.starProjection (inspectAt p i.1)) i.2
  map_add' x y := by
    rcases i with ⟨_|a,b⟩ <;> simp [coord,inspectAt,inner_add_right]
  map_smul' c x := by
    rcases i with ⟨_|a,b⟩ <;> simp [coord,inspectAt,inner_smul_right]

lemma row_bound (V : Submodule ℝ E) (i : Entries E) (p : Param E) :
    |row V i p| ≤ ‖p‖ := by
  refine (coord_bound _ _).trans ((V.norm_starProjection_apply_le _).trans ?_)
  rcases i with ⟨_|a,b⟩
  · exact norm_fst_le p
  · refine (p.2.le_opNorm _).trans ?_
    rw [OrthonormalBasis.norm_eq_one,mul_one]
    exact norm_snd_le p

lemma op_bound (M : E →L[ℝ] E) {B : ℝ} (hp : 0 ≤ B)
    (h : ∀ i : Axes E, ‖M (stdOrthonormalBasis ℝ E i)‖ ≤ B) :
    ‖M‖ ≤ finrank ℝ E * B := by
  let b := stdOrthonormalBasis ℝ E
  refine M.opNorm_le_bound (by positivity) fun x => ?_
  have he : M x = ∑ i, b.repr x i • M (b i) := by
    conv_lhs => rw [←b.sum_repr x]
    rw [map_sum]
    exact sum_congr rfl fun _ _ => map_smul _ _ _
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hf (i : Axes E) : ‖b.repr x i • M (b i)‖ ≤ B * ‖x‖ := by
    rw [norm_smul,b.repr_apply_apply,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul (h i) (coord_bound x i) (abs_nonneg _) hp
  simpa [mul_assoc] using sum_le_sum (s:=univ) fun i _ => hf i

def factor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ((finrank ℝ E:ℝ)+1)^2

omit [FiniteDimensional ℝ E] in
lemma factor_pos : 0 < factor E := by unfold factor; positivity

lemma param_bound (V : Submodule ℝ E) (p : Param E) {B : ℝ} (hp : 0 ≤ B)
    (hside : ∀ z, shadow V (p.2 z) = 0)
    (h : ∀ i, |row V i p| ≤ B) (h₀ : ∀ i, |coord (shadow V p.1) i| ≤ B) :
    ‖p‖ ≤ factor E * B := by
  rw [Prod.norm_def,max_le_iff,factor]
  constructor
  · have he := norm_le_coord (V.starProjection p.1) (B:=B) (fun i => h (none,i))
    have hh := (norm_add_le _ _).trans (add_le_add he (norm_le_coord _ h₀))
    rw [split_shadow] at hh
    nlinarith [mul_nonneg (sq_nonneg (finrank ℝ E:ℝ)) hp]
  · have he (i) : ‖p.2 (stdOrthonormalBasis ℝ E i)‖ ≤ finrank ℝ E * B := by
      have hh := norm_le_coord (V.starProjection (p.2 (stdOrthonormalBasis ℝ E i)))
        (B:=B) (fun j => h (some i,j))
      rwa [←drop_shadow,hside,sub_zero] at hh
    refine (op_bound p.2 (by positivity) he).trans ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)) hp]

end SimilarityDimension
