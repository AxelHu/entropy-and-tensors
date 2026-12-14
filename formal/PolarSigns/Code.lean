import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Prod

/-!
Removing the two auxiliary labels from an intertwiner of tagged
inclusions. Use a perfect alternating pairing on phase space and
the alternating hyperbolic pairing on the two auxiliary labels.
-/
namespace PolarSigns

variable {P Q K L T : Type*} [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup K] [AddCommGroup L] [AddCommGroup T]

abbrev Tag (P K T : Type*) [AddCommGroup K] [AddCommGroup T] :=
  P × K × (K →+ T)

def space (x : Tag P K T) : Tag P K T := (x.1,0,0)
def sub (x : Tag P K T) : Tag P K T := (0,x.2.1,0)
def inc (i : K →+ P) (x : Tag P K T) : Tag P K T := (i x.2.1,0,0)

def form (B : P →+ P →+ T) (x y : Tag P K T) :=
  B x.1 y.1 + x.2.2 y.2.1 - y.2.2 x.2.1

def restrict (f : Tag P K T →+ Tag Q L T) : P →+ Q where
  toFun p := (f (p,0,0)).1
  map_zero' := congrArg Prod.fst (map_zero f)
  map_add' p r := by simpa using congrArg Prod.fst (map_add f (p,0,0) (r,0,0))

def aux (f : Tag P K T →+ Tag Q L T) : K →+ L where
  toFun p := (f (0,p,0)).2.1
  map_zero' := congrArg (fun t => t.2.1) (map_zero f)
  map_add' p r := by simpa using congrArg (fun t => t.2.1) (map_add f (0,p,0) (0,r,0))

def extend (f : P →+ Q) (A : K →+ L) (D : L →+ K) : Tag P K T →+ Tag Q L T where
  toFun x := (f x.1,A x.2.1,x.2.2.comp D)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

structure Marked (i : K →+ P) (j : L →+ Q) (f : Tag P K T →+ Tag Q L T) : Prop where
  p (x) : f (space x) = space (f x)
  l (x) : f (sub x) = sub (f x)
  inc_eq (x) : f (inc i x) = inc j (f x)

theorem extract {i : K →+ P} {j : L →+ Q}
    {B : P →+ P →+ T} {C : Q →+ Q →+ T}
    {f : Tag P K T →+ Tag Q L T} {g : Tag Q L T →+ Tag P K T}
    (hf : Marked i j f) (hg : Marked j i g)
    (ad : ∀ x y, form C (f x) y = form B x (g y)) :
    f = extend (restrict f) (aux f) (aux g) ∧
    (∀ k, restrict f (i k) = j (aux f k)) ∧
    (∀ x y, C (restrict f x) y = B x (restrict g y)) := by
  refine ⟨?_,fun k => congrArg Prod.fst (hf.inc_eq (0,k,0)),?_⟩
  · apply AddMonoidHom.ext; intro x
    refine Prod.ext (congrArg Prod.fst (hf.p x)).symm ?_
    refine Prod.ext (congrArg (fun t => t.2.1) (hf.l x)).symm ?_
    apply AddMonoidHom.ext; intro l
    have hy := hg.l (0,l,0)
    have he := ad x (0,l,0)
    change g (0,l,0) = _ at hy
    rw [hy] at he
    simpa [form,sub,extend,aux] using he
  · intro x y
    simpa [form,restrict] using ad (x,0,0) (y,0,0)

theorem extend_marks {i : K →+ P} {j : L →+ Q}
    (f : P →+ Q) (A : K →+ L) (D : L →+ K)
    (h : ∀ k, f (i k) = j (A k)) :
    Marked i j (extend (T:=T) f A D) := by
  constructor <;> intro x <;> ext <;> simp [extend,sub,space,inc,h]

theorem extend_adj {B : P →+ P →+ T} {C : Q →+ Q →+ T}
    (f : P →+ Q) (g : Q →+ P) (A : K →+ L) (D : L →+ K)
    (h : ∀ x y, C (f x) y = B x (g y)) (x : Tag P K T) (y : Tag Q L T) :
    form C (extend f A D x) y = form B x (extend g D A y) := by
  simp [form,extend,h]

end PolarSigns
