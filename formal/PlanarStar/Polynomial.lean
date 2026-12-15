import Std
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
/-! Integral polynomial script for the local coercivity test. All
coefficients result from clearing positive factors, with no variable
division in the calculation itself. Coordinates `u,v,t` parametrize
the three open arcs in their fixed cyclic order. -/
namespace PlanarStar

inductive Poly where
 | c (v : Nat)
 | u | v | t
 | add (p q : Poly)
 | sub (p q : Poly)
 | mul (p q : Poly)

namespace Poly
instance (n : Nat) : OfNat Poly n := ⟨c n⟩
instance : Add Poly := ⟨add⟩
instance : Sub Poly := ⟨sub⟩
instance : Mul Poly := ⟨mul⟩

def val (a b c₀ : Int) : Poly → Int
 | .c m => m
 | .u => a
 | .v => b
 | .t => c₀
 | .add p q => val a b c₀ p + val a b c₀ q
 | .sub p q => val a b c₀ p - val a b c₀ q
 | .mul p q => val a b c₀ p * val a b c₀ q

def sq (p : Poly) := p * p
def cb (p : Poly) := p * p * p
def ny := t
def dy := 1+t
def nx := t*u
def dx := (1+t)*(1+u)
def nz := 1+t+t*v
def dz := (1+t)*(1+v)
def cx := sq dx - sq nx
def sx := 2*dx*nx
def cy := sq dy - sq ny
def sy := 2*dy*ny
def cz := sq dz - sq nz
def sz := 2*dz*nz
def r : Nat → Poly
 | 0 => sq dx + sq nx
 | 1 => 1
 | 2 => sq dz + sq nz
 | _ => sq dy + sq ny
def c₁ : Nat → Poly
 | 0 => cx
 | 1 => 1
 | 2 => cz
 | _ => 0 - sy
def c₂ : Nat → Poly
 | 0 => sx
 | 1 => 0
 | 2 => sz
 | _ => cy
def X (i j : Nat) : Poly :=
 if j=0 then sq (c₁ i) - sq (c₂ i) else 2*c₁ i*c₂ i
def L (i j : Nat) : Poly :=
 if i = j then 0 else
 if i=1 ∨ (j≠1 ∧ i<j) then 2*(c₁ i*c₂ j - c₂ i*c₁ j)
 else 2*(c₂ i*c₁ j - c₁ i*c₂ j)
def G (i j : Nat) :=
 1683*sq (r i)*sq (r j)-1320*r i*r j*L i j-1120*(X i 0*X j 0 + X i 1*X j 1)
def e (i : Nat) := L 0 i
def o : Nat → Poly
 | 0 => 1
 | 1 => (sz*cy-cz*sy)*(cz*cy+sz*sy)
 | 2 => sy*cy
 | _ => sz*cz
def H := 2*sz*cy*(cz*cy+sz*sy)
def J := o 1*r 1*e 1 + o 2*r 2*e 2 + o 3*r 3*e 3
def A := 395*r 0*H -176*J
def B := 36*r 0*H -11*J
def delta (i : Nat) := G 0 i+2640*r 0*r i*e i

def coef (i j : Nat) : Poly :=
 if i < 4 then
  if j=0 then 15*A*sq (r i)
  else if j<4 then if i=j then 15*A*sq (r i)*e i else 0
  else if j<6 then 10*A*X i (j-4)
  else 0-3*r 0*o (j-6)*G i (j-6)
 else if i < 6 then
  if j=0 then 11*H*X 0 (i-4) + 22*sq (r 0)*
    (o 1*X 1 (i-4)+o 2*X 2 (i-4)+o 3*X 3 (i-4))
  else if j<4 then 22*sq (r 0)*o j*X j (i-4)*e j
  else if j<6 then if i=j then 3*r 0*B else 0
  else 44*sq (r 0)*o (j-6)*X (j-6) (i-4)
 else if i=6 then
  if j=0 then 6037*sq (r 0)*H-(o 1*delta 1+o 2*delta 2+o 3*delta 3)
  else if j<4 then o j*(10560*cb (r 0)*cb (r j) -delta j*e j)
  else if j<6 then 2200*H*X 0 (j-4)
  else if j=6 then 13200*sq (sq (r 0)) else 0
 else
  let a := i-6
  if j=0 then 0 -443*sq (r 0)*sq (r a)-delta a
  else if j<4 then if j=a then 0-443*sq (r 0)*sq (r a)*e a-10560*cb (r 0)*cb (r a) else 0
  else if j<6 then 4400*sq (r 0)*X a (j-4)
  else if j=i then 13200*sq (r 0)*sq (r a) else 0

end Poly
end PlanarStar
