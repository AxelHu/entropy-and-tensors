import PolynomialSpectrum.Dilation

/-! One-dimensional power patterns; no division by a factorial is needed. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {M d : ℕ} [NeZero M] {A : Type} [AddCommGroup A]

def axis (ann : ∀ x : A, M • x = 0) (a : A) : ZMod M →+ A := by
  letI := AddCommGroup.zmodModule ann
  exact packHom (fun t => t • a) (fun x y => add_smul x y a)

omit [NeZero M] in
lemma axis_cast (ann : ∀ x : A, M • x = 0) (a : A) (n : ℕ) :
    axis ann a (n : ZMod M) = n • a := by
  letI := AddCommGroup.zmodModule ann
  exact Nat.cast_smul_eq_nsmul (R:=ZMod M) n a

lemma axis_apply (ann : ∀ x : A, M • x = 0) (a : A) (t : ZMod M) :
    axis ann a t = t.val • a := by
  rw [←axis_cast ann a t.val,ZMod.natCast_zmod_val]

lemma axis_power (ann : ∀ x : A, M • x = 0) (a : A) (t : ZMod M) (d : ℕ) :
    axis ann a (t^d) = t.val^d • a := by
  rw [←axis_cast ann a (t.val^d),Nat.cast_pow,ZMod.natCast_zmod_val]

omit [NeZero M] in
lemma times_id {f : ZMod M → ZMod M} (h : Poly d f) :
    Poly (d+1) (fun x => f x * x) := by
  induction d generalizing f with
  | zero =>
    rw [Poly] at h
    apply poly_succ.mpr
    intro a
    convert poly_const (X:=ZMod M) 0 (f 0 * a) using 1
    funext x
    rw [diff,h (x+a) 0,h x 0,mul_add,add_sub_cancel_left]
  | succ d ih =>
    apply poly_succ.mpr
    intro a
    let r : ZMod M →+ ZMod M := packHom (fun x => x*a) (fun _ _ => add_mul _ _ _)
    have ht := (h.affine (AddMonoidHom.id _) a).map r
    convert (ih (poly_succ.mp h a)).add ht using 1
    funext x
    change f (x+a)*(x+a) - f x*x = (f (x+a)-f x)*x + f (x+a)*a
    ring

omit [NeZero M] in
lemma power_poly (M d : ℕ) : Poly d (fun x : ZMod M => x^d) := by
  induction d with
  | zero => simpa using (poly_const (X:=ZMod M) 0 (1:ZMod M))
  | succ d ih => simpa only [pow_succ] using times_id ih

lemma power_direction (M d : ℕ) [NeZero M] (ann : ∀ a : A, M • a = 0) (a : A) :
    Poly d (fun t : ZMod M => t.val^d • a) := by
  simpa only [axis_power] using (power_poly M d).map (axis ann a)

end PolynomialSpectrum
