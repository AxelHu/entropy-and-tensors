import NilpotentSystems.Binomial
import PolynomialSpectrum.Joint

/-! Additive-degree arithmetic over residue rings. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum BiasSpectrum

variable {X A : Type} [AddCommGroup X] [AddCommGroup A] {n m : ℕ}

lemma increase {f : X → A} (h : Poly n f) (he : n ≤ m) : Poly m f := by
  induction he with
  | refl => exact h
  | step _ ih => exact ih.raise

variable {R : Type} [CommRing R] {f g : X → R}

lemma product (hf : Poly n f) (hg : Poly m g) : Poly (n+m) (fun x => f x * g x) := by
  induction n generalizing f m g with
  | zero =>
    rw [Poly] at hf
    let T : R →+ R := packHom (fun y => f 0 * y) (fun _ _ => mul_add _ _ _)
    rw [zero_add]
    convert hg.map T using 1
    funext x
    exact congrArg (fun y => y * g x) (hf x 0)
  | succ n hn =>
    induction m generalizing g with
    | zero =>
      rw [Poly] at hg
      let T : R →+ R := packHom (fun y => y * g 0) (fun _ _ => add_mul _ _ _)
      convert hf.map T using 1
      funext x
      exact congrArg (fun y => f x * y) (hg x 0)
    | succ m hm =>
      rw [show n+1+(m+1)=n+(m+1)+1 by omega]
      apply poly_succ.mpr
      intro a
      have h₁ := hn (poly_succ.mp hf a) (hg.affine (AddMonoidHom.id _) a)
      have h₂ := hm (poly_succ.mp hg a)
      rw [show n+1+m=n+(m+1) by omega] at h₂
      convert h₁.add h₂ using 1
      funext x
      change f (x+a) * g (x+a) - f x * g x =
        (f (x+a) - f x) * g (x+a) + f x * (g (x+a) - g x)
      ring

variable {I : Type}

abbrev Grid (M : ℕ) (I : Type) := I → ZMod M

def digits (M : ℕ) (z : Input I) : Grid M I := fun i => z i

def Shadow (S : Set (Input I)) (n : ℕ) (p : Input I → ℕ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, ∃ P : Grid M I → ZMod M,
    Poly n P ∧ ∀ x ∈ S, P (digits M x) = ↑(D * p x)

variable {S T : Set (Input I)} {p : Input I → ℕ}

lemma Shadow.narrow (hp : Shadow S n p) (ht : T ⊆ S) : Shadow T n p := by
  obtain ⟨D,hd,h⟩ := hp
  refine ⟨D,hd,fun M => ?_⟩
  obtain ⟨P,hP,he⟩ := h M
  exact ⟨P,hP,fun x hx => he x (ht hx)⟩

lemma Shadow.raise (hp : Shadow S n p) (he : n ≤ m) : Shadow S m p := by
  obtain ⟨D,hd,h⟩ := hp
  refine ⟨D,hd,fun M => ?_⟩
  obtain ⟨P,hP,e⟩ := h M
  exact ⟨P,increase hP he,e⟩

lemma Shadow.const (n c : ℕ) : Shadow S n (fun _ => c) :=
  ⟨1,by decide,fun M => ⟨_,poly_const n (c : ZMod M),fun _ _ => by simp⟩⟩

lemma Shadow.coord (i : I) : Shadow S 1 (fun z => z i) := by
  refine ⟨1,by decide,fun M => ?_⟩
  let T : Grid M I →+ ZMod M := packHom (fun z => z i) (fun _ _ => rfl)
  exact ⟨_,poly_additive 0 T,fun _ _ => by rw [one_mul];rfl⟩

end NilpotentSystems
