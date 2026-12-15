import DiagonalDimension.Box

/-! A single ambient point type for all coordinate subsystems. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω : Type*}

variable {G : Type*} [AddCommGroup G]

def keep (S : Finset I) : (I → G) →+ (I → G) where
  toFun x i := if i ∈ S then x i else 0
  map_zero' := by ext; simp
  map_add' x y := by
    funext i
    by_cases h : i ∈ S <;> simp [h]

lemma keep_val (S : Finset I) (x : I → G) (i : I) :
    keep S x i = if i ∈ S then x i else 0 := rfl

@[simp] lemma keep_yes (S : Finset I) (x : I → G) {i : I} (h : i ∈ S) :
    keep S x i = x i := if_pos h

@[simp] lemma keep_no (S : Finset I) (x : I → G) {i : I} (h : i ∉ S) :
    keep S x i = 0 := if_neg h

@[simp] lemma keep_empty (x : I → G) : keep ∅ x = 0 := by ext; simp
@[simp] lemma keep_full [Fintype I] (x : I → G) : keep univ x = x := by ext; simp

lemma keep_iff (S : Finset I) {x y : I → G} :
    keep S x = keep S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro he i hi
    simpa [hi] using congrFun he i
  · intro he
    funext i
    by_cases h : i ∈ S
    · simp [h,he _ h]
    · simp [h]

lemma keep_twice {S T : Finset I} (h : S ⊆ T) (x : I → G) :
    keep S (keep T x) = keep S x :=
  (keep_iff S).mpr (fun _ hi => keep_yes T x (h hi))

lemma keep_tag (S : Finset I) (x : I → ℝ) :
    keep S (tag x) = tag (keep S x) := by
  funext i
  by_cases h : i ∈ S <;> simp [tag,h]

lemma keep_div (S : Finset I) (x s : I → ℝ) :
    keep S (x / s) = keep S x / s := by
  funext i
  by_cases h : i ∈ S <;> simp [h]

lemma keep_mul (S : Finset I) (x s : I → ℝ) :
    keep S (s * x) = s * keep S x := by
  funext i
  by_cases h : i ∈ S <;> simp [h]

lemma keep_grid (S : Finset I) (s x : I → ℝ) :
    keep S (grid s x) = grid s (keep S x) := by
  rw [grid,keep_tag,keep_div,grid]

def trim (S : Finset I) (X : Ω → I → G) (x : Ω) := keep S (X x)

end DiagonalDimension
