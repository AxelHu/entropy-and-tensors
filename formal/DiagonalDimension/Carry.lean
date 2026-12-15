import DiagonalDimension.Box
import DiagonalDimension.Projection

/-! A single bit of carry per coordinate, for arbitrary finite joint laws. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

lemma carry (x y : ℝ) :
    ⌊x⌋ + ⌊y⌋ ≤ ⌊x+y⌋ ∧ ⌊x+y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := by
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le x,Int.floor_le y]
  · rw [←Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one x,Int.lt_floor_add_one y]

lemma same_cell {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| ≤ 1 := by
  have hh := congrArg (fun z : ℤ => (z:ℝ)) h
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x,Int.floor_le y,Int.lt_floor_add_one x,Int.lt_floor_add_one y]

variable (μ : Law Ω) (f g : Ω → I → ℝ)

theorem sum_carry :
    CE μ (tags f + tags g) (tags (f+g)) ≤ fee I 2 := by
  refine box_fee _ _ _ (by norm_num) fun x _ => ⟨(tags f + tags g) x,?_⟩
  intro y _ he
  rw [←he]
  apply in_box
  intro i
  simp only [tags,tag,Pi.add_apply]
  have h := carry (f y i) (g y i)
  omega

theorem carry_sum :
    CE μ (tags (f+g)) (tags f + tags g) ≤ fee I 2 := by
  refine box_fee _ _ _ (by norm_num) fun x _ => ⟨fun i => tags (f+g) x i - 1,?_⟩
  intro y _ he
  rw [←he]
  apply in_box
  intro i
  simp only [tags,tag,Pi.add_apply]
  have h := carry (f y i) (g y i)
  omega

lemma sum_box :
    μ.H (tags (f+g)) ≤ μ.H (tags f + tags g) + fee I 2 :=
  H_from _ _ _ (sum_carry μ f g)

lemma box_sum :
    μ.H (tags f + tags g) ≤ μ.H (tags (f+g)) + fee I 2 :=
  H_from _ _ _ (carry_sum μ f g)

variable (ν : Law Γ) (h : Γ → I → ℝ)

lemma plus_box :
    (indep μ ν).H (tags (join f h)) ≤ plus μ ν (tags f) (tags h) + fee I 2 :=
  sum_box (indep μ ν) (fun x => f x.1) (fun x => h x.2)

lemma box_plus :
    plus μ ν (tags f) (tags h) ≤ (indep μ ν).H (tags (join f h)) + fee I 2 :=
  box_sum (indep μ ν) (fun x => f x.1) (fun x => h x.2)

lemma old_box :
    μ.H (tags f) ≤ (indep μ ν).H (tags (join f h)) + fee I 2 :=
  (plus_ge_left μ ν (tags f) (tags h)).trans (box_plus μ f ν h)

end DiagonalDimension
