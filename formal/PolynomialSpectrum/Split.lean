import PolynomialSpectrum.Vertical

/-! One marked block. Its affine part splits off canonically. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {A B X Y U V : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {d : ℕ} {F : X × Y → A}

def vert (X Y : Type) [AddCommGroup X] [AddCommGroup Y] : X × Y →+ X × Y :=
  (0 : X →+ X).prodMap (AddMonoidHom.id Y)

abbrev Split (d : ℕ) (F : X × Y → A) := Good (vert X Y) d F

def leftPart (F : X × Y → A) (p : X × Y) := F (p.1,0)
def slope (F : X × Y → A) (p : X × Y) := F p - F (p.1,0)

lemma Good.leftGood (h : Split d F) : Split d (leftPart F) :=
  h.pull ((AddMonoidHom.id X).prodMap (0 : Y →+ Y)) (fun _ => rfl)

lemma Good.slopeGood (h : Split d F) : Split d (slope F) := h.sub h.leftGood

lemma Good.linear_slope (h : Split d F) (x : X) (a b : Y) :
    slope F (x,a+b) = slope F (x,a) + slope F (x,b) := by
  have e := h.flat (x,0) (0,a) (0,b)
  change F (x+0+0,0+a+b) - F (x+0,0+a) = F (x+0,0+b) - F (x,0) at e
  simp only [add_zero,zero_add] at e
  simp only [slope]
  rw [sub_eq_iff_eq_add.mp e]
  abel

lemma Good.nsmul_slope (h : Split d F) (x : X) (a : Y) (n : ℕ) :
    F (x,n • a) - F (x,0) = n • slope F (x,a) :=
  map_nsmul (packHom (fun y => slope F (x,y)) (h.linear_slope x)) n a

lemma Split.intro (hp : Poly d F)
    (h : ∀ x a b, F (x,a+b) = F (x,a) + F (x,b)) : Split d F := by
  refine ⟨hp,?_⟩
  rintro ⟨x,y⟩ ⟨u,v⟩ ⟨w,z⟩
  change F (x+0+0,y+v+z) - F (x+0,y+v) = F (x+0,y+z) - F (x,y)
  simp only [add_zero,h,add_sub_cancel_left]

lemma Split.constant_y {f : X → A} (hp : Poly d f) :
    Split d (fun p : X × Y => f p.1) := by
  refine ⟨hp.pull (AddMonoidHom.fst X Y),?_⟩
  intro x y z
  change f (x.1+0+0) - f (x.1+0) = f (x.1+0) - f x.1
  simp

def restrict (F : X × Y → A) (a : X) (h : U →+ X) (k : V →+ Y)
    (p : U × V) := F (a+h p.1,k p.2)

lemma Good.restrict (hf : Split d F) (a : X) (h : U →+ X) (k : V →+ Y) :
    Split d (restrict F a h k) := by
  have he (p : U × V) : (h.prodMap k) (vert U V p) = vert X Y (h.prodMap k p) :=
    Prod.ext (map_zero h) rfl
  convert (hf.translate (a,0)).pull (h.prodMap k) he using 1
  funext p
  change F (a+h p.1,k p.2) = F (h p.1+a,k p.2+0)
  rw [add_zero,add_comm a]

end PolynomialSpectrum
