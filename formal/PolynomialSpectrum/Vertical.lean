import PolynomialSpectrum.Difference

/-! Affine behavior on the marked directions survives translation and degree reduction. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {X Y A B : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
  [AddCommGroup B] {d : ℕ} {f g : X → A} {V : X →+ X} {W : Y →+ Y}

structure Good (V : X →+ X) (d : ℕ) (f : X → A) : Prop where
  poly : Poly d f
  flat : ∀ x y z, f (x + V y + V z) - f (x + V y) = f (x + V z) - f x

lemma Poly.good (hf : Poly d f) : Good 0 d f := ⟨hf,fun _ _ _ => by simp⟩

lemma good_const (V : X →+ X) (d : ℕ) (a : A) : Good V d (fun _ => a) :=
  ⟨poly_const _ _,fun _ _ _ => rfl⟩

lemma Good.raise (hf : Good V d f) : Good V (d+1) f := ⟨hf.poly.raise,hf.flat⟩

lemma Good.sub (hf : Good V d f) (hg : Good V d g) :
    Good V d (fun x => f x - g x) := by
  refine ⟨hf.poly.sub hg.poly,?_⟩
  intro x y z
  rw [sub_sub_sub_comm,hf.flat,hg.flat,sub_sub_sub_comm]

lemma Good.translate (hf : Good V d f) (a : X) : Good V d (fun x => f (x+a)) := by
  refine ⟨hf.poly.affine (AddMonoidHom.id _) a,?_⟩
  intro x y z
  rw [add_right_comm (x + V y),add_right_comm x (V y),add_right_comm x (V z),hf.flat]

lemma Good.delta (hf : Good V (d+1) f) (a : X) : Good V d (diff f a) :=
  ⟨poly_succ.mp hf.poly a,((hf.translate a).sub hf).flat⟩

lemma Good.pull (hf : Good V d f) (φ : Y →+ X) (h : ∀ y, φ (W y) = V (φ y)) :
    Good W d (fun y => f (φ y)) := by
  refine ⟨hf.poly.pull φ,?_⟩
  intro x y z
  simp only [map_add,h,hf.flat]

lemma Good.map (hf : Good V d f) (φ : A →+ B) :
    Good V d (fun x => φ (f x)) := by
  refine ⟨hf.poly.map φ,?_⟩
  intro x y z
  rw [←map_sub,←map_sub,hf.flat]

lemma good_pi {ι : Type} {F : X → ι → A} :
    Good V d F ↔ ∀ i, Good V d (fun x => F x i) :=
  ⟨fun h i => ⟨poly_pi.mp h.poly i,fun x y z => congrFun (h.flat x y z) i⟩,
    fun h => ⟨poly_pi.mpr fun i => (h i).poly,fun x y z => funext fun i => (h i).flat x y z⟩⟩

lemma Poly.pair {U A B : Type} [AddCommGroup U] [AddCommGroup A] [AddCommGroup B]
    {f : U → A} {g : U → B} (h : Poly d f) (k : Poly d g) :
    Poly d (fun x => (f x,g x)) := by
  induction d generalizing f g with
  | zero =>
    rw [Poly] at *
    intro x y
    rw [h x y,k x y]
  | succ d ih =>
    exact poly_succ.mpr fun a => ih (poly_succ.mp h a) (poly_succ.mp k a)

lemma Good.pair (hf : Good V d f) {g : X → B} (hg : Good V d g) :
    Good V d (fun x => (f x,g x)) :=
  ⟨hf.poly.pair hg.poly,fun x y z => Prod.ext (hf.flat x y z) (hg.flat x y z)⟩

end PolynomialSpectrum
