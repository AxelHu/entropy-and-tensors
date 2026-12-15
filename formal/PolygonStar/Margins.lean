import PolygonStar.Bounds

/-! Rational bounds on the difference of two arctangents.
The two booleans encode the direction of comparison and the
continued fraction used. All denominator factors are positive. -/
namespace PolygonStar.Margins
open PlanarStar
open PlanarStar.Poly (sq cb u t)
set_option maxRecDepth 32000

def a (rev : Bool) := if rev then u else u+t
def b (rev : Bool) := if rev then u+t else u
def r := 1+u+t
def diff (v : Bool) := (a v-b v)*r
def den (v : Bool) := sq r+a v*b v
def X (v : Bool) := sq (a v)+sq r
def Y (v : Bool) := sq (b v)+sq r

def P (high : Bool) (x y : Poly) : Poly :=
  if high then 256*cb x+3171*sq x*y+4970*x*sq y+1155*cb y
  else 31*x*y+15*sq y
def Q (high : Bool) (x y : Poly) : Poly :=
  if high then 925*cb x+4725*sq x*y+5355*x*sq y+1155*cb y
  else 9*sq x+36*x*y+15*sq y

def W (v k : Bool) := diff v*P k (sq (diff v)) (sq (den v))
def V (v k : Bool) := den v*Q k (sq (diff v)) (sq (den v))
def F (v k : Bool) := (a v-b v)*r*V v k-Y v*W v k
def G (v k : Bool) := 2*a v*sq (sq r-sq (a v))*V v k+
  3*(b v*V v k+r*W v k)*sq (X v)-5*a v*sq r*(sq r-sq (a v))*V v k
def J (v k : Bool) := 3*(b v*V v k+r*W v k)*sq (X v)+
  5*a v*sq r*(sq r-sq (a v))*V v k-8*a v*sq (sq r)*V v k
def R (v : Bool) := (a v-b v)*(16*Y v*sq (a v)+
  (16*Y v*b v-9*cb (b v))*a v-9*sq (b v)*sq r)
def D (v k : Bool) := F v k*G v k*256*sq (Y v)-2*r*sq (R v)*sq (V v k)

end PolygonStar.Margins
