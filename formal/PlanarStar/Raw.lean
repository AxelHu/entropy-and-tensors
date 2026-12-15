import PlanarStar.Certificate

/-! Reading the certificate as a ten-variable homogeneous system. -/
namespace PlanarStar
open Matrix Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 1200

structure Panel where
  r : ℕ → ℝ
  e : ℕ → ℝ
  X : ℕ → ℕ → ℝ
  G : ℕ → ℕ → ℝ
  o : ℕ → ℝ
  delta : ℕ → ℝ
  H : ℝ
  A : ℝ
  B : ℝ

def table (p : Site) : Panel :=
  ⟨fun i => (Poly.r i).real p,fun i => (Poly.e i).real p,fun i j => (Poly.X i j).real p,
    fun i j => (Poly.G i j).real p,fun i => (Poly.o i).real p,fun i => (Poly.delta i).real p,
    Poly.H.real p,Poly.A.real p,Poly.B.real p⟩

namespace Panel
variable (D : Panel)

def sqr (x : ℝ) := x*x
def cube (x : ℝ) := x*x*x
def entry (i j : Nat) : ℝ :=
 if i < 4 then
  if j=0 then 15*D.A*sqr (D.r i)
  else if j<4 then if i=j then 15*D.A*sqr (D.r i)*D.e i else 0
  else if j<6 then 10*D.A*D.X i (j-4)
  else 0-3*D.r 0*D.o (j-6)*D.G i (j-6)
 else if i < 6 then
  if j=0 then 11*D.H*D.X 0 (i-4) + 22*sqr (D.r 0)*
    (D.o 1*D.X 1 (i-4)+D.o 2*D.X 2 (i-4)+D.o 3*D.X 3 (i-4))
  else if j<4 then 22*sqr (D.r 0)*D.o j*D.X j (i-4)*D.e j
  else if j<6 then if i=j then 3*D.r 0*D.B else 0
  else 44*sqr (D.r 0)*D.o (j-6)*D.X (j-6) (i-4)
 else if i=6 then
  if j=0 then 6037*sqr (D.r 0)*D.H-(D.o 1*D.delta 1+D.o 2*D.delta 2+D.o 3*D.delta 3)
  else if j<4 then D.o j*(10560*cube (D.r 0)*cube (D.r j) -D.delta j*D.e j)
  else if j<6 then 2200*D.H*D.X 0 (j-4)
  else if j=6 then 13200*sqr (sqr (D.r 0)) else 0
 else
  let a := i-6
  if j=0 then 0 -443*sqr (D.r 0)*sqr (D.r a)-D.delta a
  else if j<4 then if j=a then 0-443*sqr (D.r 0)*sqr (D.r a)*D.e a-10560*cube (D.r 0)*cube (D.r a) else 0
  else if j<6 then 4400*sqr (D.r 0)*D.X a (j-4)
  else if j=i then 13200*sqr (D.r 0)*sqr (D.r a) else 0


@[simp] lemma num0 (p : Site) : Poly.real p 0 = 0 := by
  change ((0:ℕ):ℝ) = _
  norm_num
@[simp] lemma num1 (p : Site) : Poly.real p 1 = 1 := by
  change ((1:ℕ):ℝ) = _
  norm_num
@[simp] lemma num2 (p : Site) : Poly.real p 2 = 2 := by
  change ((2:ℕ):ℝ) = _
  norm_num
@[simp] lemma num3 (p : Site) : Poly.real p 3 = 3 := by
  change ((3:ℕ):ℝ) = _
  norm_num
@[simp] lemma num10 (p : Site) : Poly.real p 10 = 10 := by
  change ((10:ℕ):ℝ) = _
  norm_num
@[simp] lemma num11 (p : Site) : Poly.real p 11 = 11 := by
  change ((11:ℕ):ℝ) = _
  norm_num
@[simp] lemma num15 (p : Site) : Poly.real p 15 = 15 := by
  change ((15:ℕ):ℝ) = _
  norm_num
@[simp] lemma num22 (p : Site) : Poly.real p 22 = 22 := by
  change ((22:ℕ):ℝ) = _
  norm_num
@[simp] lemma num44 (p : Site) : Poly.real p 44 = 44 := by
  change ((44:ℕ):ℝ) = _
  norm_num
@[simp] lemma num443 (p : Site) : Poly.real p 443 = 443 := by
  change ((443:ℕ):ℝ) = _
  norm_num
@[simp] lemma num2200 (p : Site) : Poly.real p 2200 = 2200 := by
  change ((2200:ℕ):ℝ) = _
  norm_num
@[simp] lemma num4400 (p : Site) : Poly.real p 4400 = 4400 := by
  change ((4400:ℕ):ℝ) = _
  norm_num
@[simp] lemma num6037 (p : Site) : Poly.real p 6037 = 6037 := by
  change ((6037:ℕ):ℝ) = _
  norm_num
@[simp] lemma num10560 (p : Site) : Poly.real p 10560 = 10560 := by
  change ((10560:ℕ):ℝ) = _
  norm_num
@[simp] lemma num13200 (p : Site) : Poly.real p 13200 = 13200 := by
  change ((13200:ℕ):ℝ) = _
  norm_num

lemma interpret (p : Site) (i j : ℕ) :
    (Poly.coef i j).real p = (table p).entry i j := by
  have hi (a b : Poly) (q : Prop) [Decidable q] :
      Poly.real p (if q then a else b) = if q then Poly.real p a else Poly.real p b := by
    split <;> rfl
  simp only [Poly.coef,entry,table,hi,Poly.real_add,Poly.real_mul,Poly.real_sub,
    Poly.sq,Poly.cb,sqr,cube]
  simp

abbrev Vec (n : ℕ) := Fin n → ℝ
def vector (F : ℝ) (d : Vec 3) (z : Vec 2) (g : Vec 4) : Vec 10 :=
  ![g 1,g 2,g 3,g 0,d 0,d 1,d 2,F,z 0,z 1]

def value (F : ℝ) (d : Vec 3) : Vec 4 :=
  Fin.cons F fun i => F+D.e i.succ * d i

def first (f : Vec 4) (z : Vec 2) (g : Vec 4) (i : Fin 4) :=
  15*D.A*D.r i^2*f i + 10*D.A*(∑ k : Fin 2, D.X i k*z k) -
   3*D.r 0*(∑ j : Fin 4, D.o j*D.G i j*g j)

def second (f : Vec 4) (z : Vec 2) (g : Vec 4) (k : Fin 2) :=
  3*D.r 0*D.B*z k + 44*D.r 0^2*(∑ i : Fin 4, D.o i*D.X i k*g i) + 11*D.H*D.X 0 k*f 0 +
   22*D.r 0^2*(∑ i : Fin 3, D.o i.succ*D.X i.succ k*f i.succ)

def third (f : Vec 4) (z : Vec 2) (g : Vec 4) (d : Vec 3) :=
  13200*D.r 0^4*g 0+6037*D.r 0^2*D.H*f 0+
   (∑ i : Fin 3, D.o i.succ*(10560*D.r 0^3*D.r i.succ^3*d i-D.delta i.succ*f i.succ))+
   2200*D.H*(∑ k : Fin 2, D.X 0 k*z k)

def fourth (f : Vec 4) (z : Vec 2) (g : Vec 4) (d : Vec 3) (i : Fin 3) :=
  13200*D.r 0^2*D.r i.succ^2*g i.succ-443*D.r 0^2*D.r i.succ^2*f i.succ-
   10560*D.r 0^3*D.r i.succ^3*d i-D.delta i.succ*f 0+
   4400*D.r 0^2*(∑ k : Fin 2, D.X i.succ k*z k)

def out (f : Vec 4) (z : Vec 2) (g : Vec 4) (d : Vec 3) : Vec 10 :=
  ![D.fourth f z g d 0,D.fourth f z g d 1,D.fourth f z g d 2,D.third f z g d,
    D.first f z g 1,D.first f z g 2,D.first f z g 3,D.first f z g 0,
    D.second f z g 0,D.second f z g 1]


end Panel
end
end PlanarStar
