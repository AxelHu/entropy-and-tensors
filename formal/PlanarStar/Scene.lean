import PlanarStar.Raw

/-! Unscaled equations. Index 0 is the observer and indices 1,2,3
are the support of the balanced probability measure. -/
open Finset
namespace PlanarStar
open Panel
noncomputable section
set_option maxHeartbeats 1000000
structure Scene where
  X : Fin 4 → Vec 2
  K : Fin 4 → Vec 4
  w : Vec 3
  l : Vec 3

namespace Scene
variable (S : Scene)

def m := ∑ i : Fin 3, S.w i*S.l i
def A := 395/264 - (2/3)*S.m
def B := 18/11 - S.m/2
def cross (i : Fin 3) := S.l i/5 + S.K 0 i.succ/10
def proj (z : Vec 2) (i : Fin 4) := ∑ k, S.X i k*z k
def gap (f : Vec 4) (i : Fin 3) := (f i.succ - f 0)/S.l i

def tail (f : Vec 4) (z : Vec 2) (i : Fin 3) :=
  (443/13200)*f i.succ + (4/5)*S.gap f i + S.cross i*f 0 - S.proj z i.succ/3
def head (f : Vec 4) (z : Vec 2) :=
  (-6037/13200)*f 0 + (∑ i : Fin 3, S.w i*(S.cross i*f i.succ - (4/5)*S.gap f i))
   - S.proj z 0/6
def charge (f : Vec 4) (z : Vec 2) : Vec 4 :=
  Fin.cons (S.head f z) (fun i => S.w i*S.tail f z i)

def spring (f : Vec 4) (k : Fin 2) := S.X 0 k*f 0/6+
  (∑ i : Fin 3, S.w i*S.X i.succ k*f i.succ)/3

structure Critical (f : Vec 4) (z : Vec 2) : Prop where
  first : ∀ i : Fin 4, S.A * (f i+(2/3)*S.proj z i) =
    ∑ j : Fin 4, S.K i j*S.charge f z j
  second : ∀ k : Fin 2, S.B*z k + (2/3)*(∑ i, S.X i k*S.charge f z i)+
    S.spring f k = 0

end Scene

namespace Panel

/-- Positive denominator identities needed to read off the critical equations. -/
structure Scales (D : Panel) (S : Scene) : Prop where
  pos : ∀ i : Fin 4, 0 < D.r i
  edge : ∀ i : Fin 3, 0 < S.l i
  A : D.A = 264*D.H*D.r 0*S.A
  B : D.B = 22*D.H*D.r 0*S.B
  o : D.o 0 = 1
  w : ∀ i : Fin 3, D.o i.succ * D.r i.succ^2 = D.H*S.w i
  x : ∀ (i : Fin 4) (k : Fin 2), D.X i k = D.r i^2*S.X i k
  k : ∀ (i j : Fin 4), D.G i j = 1320*D.r i^2*D.r j^2*S.K i j
  edgeScale : ∀ i : Fin 3, D.e i.succ = D.r 0 * D.r i.succ * S.l i
  delta : ∀ i : Fin 3, D.delta i.succ = 13200*D.r 0^2*D.r i.succ^2*S.cross i

variable {D : Panel} {S : Scene}

def discr (D : Panel) (f : Vec 4) (i : Fin 3) := (f i.succ - f 0)/D.e i.succ
def aux (D : Panel) (S : Scene) (f : Vec 4) (z : Vec 2) : Vec 4 :=
  Fin.cons (D.H*S.head f z/D.r 0^2) (S.tail f z)

namespace Scales
variable (h : Scales D S)
include h

lemma value_eq (f : Vec 4) : D.value (f 0) (D.discr f) = f := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have hp : 0 < D.e i.succ := by
      rw [h.edgeScale]
      exact mul_pos (mul_pos (h.pos 0) (h.pos i.succ)) (h.edge i)
    change f 0+D.e i.succ*((f i.succ - f 0)/D.e i.succ) = f i.succ
    rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]

lemma gap_eq (f : Vec 4) (i : Fin 3) :
    D.r 0 * D.r i.succ * D.discr f i = S.gap f i := by
  have h0 : 0 < D.r 0 := h.pos 0
  have h1 := h.pos i.succ
  have hl := h.edge i
  rw [discr,h.edgeScale,Scene.gap]
  field_simp

lemma aux_eq (f : Vec 4) (z : Vec 2) (i : Fin 4) :
    D.o i*D.r i^2*D.aux S f z i = D.H*S.charge f z i := by
  cases i using Fin.cases with
  | zero =>
    have h0 : 0 < D.r 0 := h.pos 0
    change D.o 0 * D.r 0 ^ 2 * (D.H*S.head f z / D.r 0 ^ 2) = D.H * S.head f z
    rw [h.o,one_mul, mul_div_cancel₀ _ (pow_ne_zero 2 h0.ne')]
  | succ i =>
    change D.o i.succ*D.r i.succ^2*S.tail f z i = D.H*(S.w i*S.tail f z i)
    rw [h.w,mul_assoc]

lemma proj_eq (z : Vec 2) (i : Fin 4) :
    (∑ k : Fin 2, D.X i k*z k) = D.r i^2*S.proj z i := by
  simp only [Scene.proj,h.x,mul_sum,mul_assoc]

end Scales
end Panel
end
end PlanarStar
