import PolygonStar.Bounds

/-! Contact face of the local quadratic estimate. In the polynomial
coordinates u and t, the two nontrivial half-angle parameters are
u/(1+u+t) and (u+t)/(1+u+t). Slots 0–2 are the three kernel
coefficients and slots 3–4 the two coordinates of the linear term. -/
namespace PolygonStar.Contact
open PlanarStar
open PlanarStar.Poly (sq cb u t)
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

def d := 1+u+t
def cy := sq d - sq u
def sy := 2*u*d
def cz := sq d - sq (u+t)
def sz := 2*(u+t)*d
def s := sq u + sq d
def r := sq (u+t) + sq d
def dot := cz*cy+sz*sy
def h := 2*sz*cy*dot
def o := (sz*cy-cz*sy)*dot
def b := sy*cy
def w := sz*cz
def e := 2*sz
def f := 2*cy
def k := 2*dot
def m := b*r*e+w*s*f
def A := 19750*h-8800*m-9240*o
def B := 21600*h-6600*m-9240*o

def lin (v₁ v₂ : Poly) (i : ℕ) : Poly := if i=3 then v₁ else if i=4 then v₂ else 0
def X := lin 1 0
def Y := lin (sq cz-sq sz) (2*cz*sz)
def Z := lin (sq sy-sq cy) (0-2*cy*sy)
def g (r s e : Poly) (x y : ℕ → Poly) :=
  1683*sq r*sq s-1320*r*s*e-1120*(x 3*y 3+x 4*y 4)
def a₁ := g 1 r e X Y
def a₂ := g 1 s f X Z
def a₃ := g r s k Y Z
def row (a b c : Poly) (x : ℕ → Poly) (i : ℕ) : Poly :=
  if i=0 then a else if i=1 then b else if i=2 then c else 0-880*x i

def F := row 563 a₁ a₂ X
def H := row a₁ (563*sq (sq r)) a₃ Y
def L := row a₂ a₃ (563*sq (sq s)) Z
def T (i : ℕ) := H i-sq r*F i
def R (i : ℕ) := L i-sq s*F i
def body (i j : ℕ) : Poly :=
  if i<3 ∧ j<3 then 1320*A*(if i=0 then F j else if i=1 then H j else L j)
  else if i=j then (1320*1320)*B else 0

def bil (i j : ℕ) (x y : ℕ → Poly) := x i*y j+x j*y i
def diag (i j : ℕ) (x : ℕ → Poly) := x i*x j
def boost (i j : ℕ) (w r e a : Poly) (H T y : ℕ → Poly) :=
  w*(e*(0-443*diag i j H-(2640*r*e+a)*bil i j H F+
    4400*1320*bil i j H y)-10560*r*diag i j T)

def coeff (i j : ℕ) :=
  (body i j+(6037*h-1569*o)*diag i j F+2200*1320*(h+2*o)*bil i j F X)*
  sq r*sq s*e*f + sq s*f*boost i j b r e a₁ H T Y + sq r*e*boost i j w s f a₂ L R Z

lemma budget : ∀ i j : Fin 5, Budget (coeff i j) := by decide +kernel
end PolygonStar.Contact
