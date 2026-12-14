import PowerCover.Wreath

/-! Three quotient frames for the regular wreath construction. -/
namespace PowerCover
open RegularWreathProduct
variable {V A : Type*} [Group V] [Group A]

lemma frame (x x' : V ≀ᵣ A) (t : A) :
    (x * x'⁻¹).left t = x.left t * (x'.left ((x.right * x'.right⁻¹)⁻¹*t))⁻¹ := by
  simp [mul_assoc]

lemma frames (x x' y y' z z' : V ≀ᵣ A)
    (h : (x * x'⁻¹) * (y * y'⁻¹) * (z * z'⁻¹) = 1) :
    let a := x.right * x'.right⁻¹
    let b := a * (y.right * y'.right⁻¹)
    b * (z.right * z'.right⁻¹) = 1 ∧
    ∀ t, (x.left t * (x'.left (a⁻¹*t))⁻¹) *
      (y.left (a⁻¹*t) * (y'.left (b⁻¹*t))⁻¹) *
      (z.left (b⁻¹*t) * (z'.left t)⁻¹) = 1 := by
  let a := x.right * x'.right⁻¹
  let b := a * (y.right * y'.right⁻¹)
  have endpt : b * (z.right * z'.right⁻¹) = 1 := congrArg RegularWreathProduct.right h
  refine ⟨endpt, fun t => ?_⟩
  have m := congrFun (congrArg RegularWreathProduct.left h) t
  change (x * x'⁻¹).left t * (y * y'⁻¹).left (a⁻¹ * t) *
    (z * z'⁻¹).left (b⁻¹ * t) = 1 at m
  have e : (y.right * y'.right⁻¹)⁻¹ * (a⁻¹ * t) = b⁻¹ * t := by
    rw [← mul_assoc,← mul_inv_rev]
  have e' : (z.right * z'.right⁻¹)⁻¹ * (b⁻¹ * t) = t := by
    rw [← mul_assoc,← mul_inv_rev, endpt, inv_one, one_mul]
  rwa [frame,frame,frame,e,e'] at m

end PowerCover
