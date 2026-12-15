import SimilarityDimension.Dither

/-! Entropy comparisons for finite grid observations, allowing a bounded position error or a fixed similarity. -/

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

lemma dither_zero (x : E) : dither (0:Fin m) x = bucket x := by
  funext i
  simp [dither,tick,bucket,tag]

omit [NeZero m] in
lemma dither_comp (s : Fin m) (μ : Law Ω) (f g : Ω → E) {n : ℕ}
    (ha : ∀ x y, 0 < μ.p x → 0 < μ.p y → ‖f y - f x‖ ≤ finrank ℝ E →
      ‖g y-g x‖ ≤ n)
    (hb : ∀ x y, 0 < μ.p x → 0 < μ.p y → ‖g y - g x‖ ≤ finrank ℝ E →
      ‖f y-f x‖ ≤ n) :
    |μ.H (fun x => dither s (f x)) - μ.H (fun x => bucket (g x))| ≤ cellFee E n := by
  letI : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt s.isLt)⟩
  have h₁ := H_from μ (fun x => bucket (g x)) _ (dither_fee s μ _ f
    (fun x y hx hy e => hb x y hx hy (bucket_bound e)))
  have h₂ := H_from μ (fun x => dither s (f x)) _ (dither_fee (0:Fin m) μ _ g
    (fun x y hx hy e => ha x y hx hy (dither_bound e)))
  simp only [dither_zero] at h₂
  rw [abs_le]
  constructor <;> linarith

omit [NeZero m] in
lemma dither_near (s : Fin m) (μ : Law Ω) (f g : Ω → E) {R : ℕ}
    (h : ∀ x, ‖f x-g x‖ ≤ R) :
    |μ.H (fun x => dither s (f x)) - μ.H (fun x => bucket (g x))| ≤
      cellFee E (finrank ℝ E+2*R) := by
  have aux (u v : Ω → E) (hu : ∀ x, ‖u x - v x‖ ≤ R)
      (x y : Ω) (_ : 0 < μ.p x) (_ : 0 < μ.p y) (hh : ‖u y-u x‖ ≤ (finrank ℝ E:ℝ)) :
      ‖v y-v x‖ ≤ ((finrank ℝ E+2*R:ℕ):ℝ) := by
    have h₁ := dist_triangle (v y) (u y) (v x)
    have h₂ := dist_triangle (u y) (u x) (v x)
    rw [dist_comm (v y) (u y)] at h₁
    simp only [dist_eq_norm] at h₁ h₂
    push_cast
    linarith [hu x,hu y]
  exact dither_comp s μ f g (aux f g h) (aux g f (fun x => by rw [norm_sub_rev]; apply h))

end SimilarityDimension
