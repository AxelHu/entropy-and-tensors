import BiasSpectrum.Conductor
import Mathlib.Combinatorics.Hindman

/-! Additive degree on arbitrary abelian groups. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {X Y A B : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
  [AddCommGroup B] {d : ℕ} {f g : X → A}

def diff (f : X → A) (h x : X) := f (x+h) - f x

def Poly : ℕ → (X → A) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ h, Poly d (diff f h)

lemma poly_succ : Poly (d+1) f ↔ ∀ h, Poly d (diff f h) := by rw [Poly]

lemma poly_const (d : ℕ) (a : A) : Poly d (fun _ : X => a) := by
  induction d generalizing a with
  | zero => rw [Poly]; exact fun _ _ => rfl
  | succ d ih => exact poly_succ.mpr fun _ => ih (a-a)

lemma Poly.raise (hf : Poly d f) : Poly (d+1) f := by
  induction d generalizing f with
  | zero =>
    rw [Poly] at hf
    apply poly_succ.mpr
    intro h
    rw [Poly]
    intro x y
    simp [diff, hf (x+h) x,hf (y+h) y]
  | succ d ih => exact poly_succ.mpr fun h => ih (poly_succ.mp hf h)

lemma Poly.sub (hf : Poly d f) (hg : Poly d g) :
    Poly d (fun x => f x - g x) := by
  induction d generalizing f g with
  | zero =>
    rw [Poly] at *
    intro x y
    rw [hf x y,hg x y]
  | succ d ih =>
    apply poly_succ.mpr
    intro h
    convert ih (poly_succ.mp hf h) (poly_succ.mp hg h) using 1
    funext x
    simp only [diff]
    abel

lemma Poly.affine (hf : Poly d f) (φ : Y →+ X) (x : X) :
    Poly d (fun y => f (φ y + x)) := by
  induction d generalizing f with
  | zero => rw [Poly] at *; exact fun _ _ => hf _ _
  | succ d ih =>
    apply poly_succ.mpr
    intro h
    convert ih (poly_succ.mp hf (φ h)) using 1
    funext y
    rw [diff,map_add,add_right_comm,diff]

lemma Poly.pull (hf : Poly d f) (φ : Y →+ X) : Poly d (fun x => f (φ x)) := by
  simpa using hf.affine φ 0

lemma Poly.map (hf : Poly d f) (φ : A →+ B) : Poly d (fun x => φ (f x)) := by
  induction d generalizing f with
  | zero => rw [Poly] at *; intro x y;rw [hf x y]
  | succ d ih =>
    apply poly_succ.mpr
    intro h
    simpa [diff] using ih (poly_succ.mp hf h)

lemma poly_pi {ι : Type} {F : X → ι → A} :
    Poly d F ↔ ∀ i, Poly d (fun x => F x i) := by
  induction d generalizing F with
  | zero =>
    simp only [Poly]
    exact ⟨fun h i x y => congrFun (h x y) i, fun h x y => funext fun i => h i x y⟩
  | succ d ih =>
    simp only [poly_succ, ih]
    exact ⟨fun h i x => h x i, fun h x i => h i x⟩

end PolynomialSpectrum
