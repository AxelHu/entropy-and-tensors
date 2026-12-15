import SimilarityDimension.Mesh
import SimilarityDimension.Grid

/-! Finite translated integer boxes: mismatch probability, Euclidean error and exact nesting. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω K : Type*} [Fintype Ω]

open Real Module
variable {m : ℕ} [NeZero m]

def dither (s : Fin m) (x : E) : Label E := fun i => tick s (coord x i)
def look (s : Fin m) (t : ℝ) (x : E) := dither s (exp t • x)

lemma coord_smul (c : ℝ) (x : E) (i : Axes E) :
    coord (c • x) i = c * coord x i := inner_smul_right _ _ _

lemma look_nest {x y : E} {t : ℝ} {s : Fin m}
    (h : look s (t+width m) x = look s (t+width m) y) : look s t x = look s t y := by
  funext i
  apply tick_nest
  have he := congrFun h i
  simp only [look,dither,coord_smul,exp_add,mul_comm (exp t) (exp (width m)),mul_assoc] at he
  simpa only [coord_smul] using he

omit [NeZero m] in
lemma dither_bound {s : Fin m} {x y : E} (h : dither s x = dither s y) :
    ‖x-y‖ ≤ (finrank ℝ E:ℝ) := by
  refine (norm_le_coord _ (B := 1) ?_).trans_eq (mul_one _)
  intro i
  rw [coord_sub,abs_le]
  let q := s.val/(m:ℝ)
  have he : ⌊coord x i + q⌋ = ⌊coord y i + q⌋ := congrFun h i
  constructor <;> linarith [Int.floor_le (coord x i + q), Int.floor_le (coord y i + q),
    Int.lt_floor_add_one (coord x i+q),Int.lt_floor_add_one (coord y i+q),
    congrArg (Int.cast (R:=ℝ)) he]

theorem dither_loss {x y : E} (h : ‖x-y‖*m < 1) :
    mean (uniform (Fin m)) (fun s => mark (dither s x ≠ dither s y)) ≤
      (finrank ℝ E:ℝ)/m := by
  have hb (s : Fin m) : mark (dither s x ≠ dither s y) ≤
      ∑ i : Axes E, mark (tick s (coord x i) ≠ tick s (coord y i)) := by
    by_cases he : dither s x = dither s y
    · rw [mark_false (not_not.mpr he)]
      exact sum_nonneg fun _ _ => mark_nn _
    obtain ⟨i,hi⟩ : ∃ i, dither s x i ≠ dither s y i := not_forall.mp (mt funext he)
    refine le_trans ?_ (single_le_sum (f:=fun i => mark (tick s (coord x i) ≠ tick s (coord y i)))
      (fun j _ => mark_nn _) (mem_univ i))
    exact mark_mono (fun _ => hi)
  refine (mean_mono _ hb).trans ?_
  rw [mean_sum]
  have hi (i : Axes E) : |coord x i - coord y i| * m < 1 :=
    (mul_le_mul_of_nonneg_right (by rw [←coord_sub]; apply coord_bound)
      (Nat.cast_nonneg _)).trans_lt h
  simpa [div_eq_mul_inv] using sum_le_sum (s:=univ) (fun i _ => tick_mismatch (hi i))

omit [NeZero m] in
theorem dither_fee (s : Fin m) (μ : Law Ω) (k : Ω → K) (f : Ω → E) {R : ℕ}
    (h : ∀ x y, 0 < μ.p x → 0 < μ.p y → k y = k x → ‖f y - f x‖ ≤ R) :
    CE μ k (fun x => dither s (f x)) ≤ cellFee E R := by
  refine close_fee μ k (fun x i => coord (f x) i + (s.val:ℝ)/m) (n:=R) ?_
  intro x y hx hy e i
  rw [add_sub_add_right_eq_sub,←coord_sub]
  exact (coord_bound _ _).trans (h x y hx hy e)

end SimilarityDimension
