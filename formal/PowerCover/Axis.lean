import PowerCover.Frames
import PowerCover.Sets

/-! One exceptional coordinate in a regular action. -/
noncomputable section
namespace PowerCover.Axis
variable {V A : Type*} [Group V] [Group A] [DecidableEq A]

abbrev Nonunit (V : Type*) [One V] := {v : V // v ≠ 1}
abbrev Word (A V : Type*) [One A] [One V] := V × (Nonunit A → Nonunit V)
abbrev Block (V : Type*) := V × V × V

def X (x : Word A V) (t : A) : Block V :=
  if h : t = 1 then (1,x.1,1) else ((x.2 ⟨t,h⟩).val,1,1)

def Y (x : Word A V) (t : A) : Block V :=
  if h : t = 1 then (1,1,x.1) else (1,(x.2 ⟨t,h⟩).val,1)

def Z (x : Word A V) (t : A) : Block V :=
  if h : t = 1 then (x.1,1,1) else (1,1,(x.2 ⟨t,h⟩).val)

def C (x x' y y' z z' : Word A V) (r s t : A) : Block V :=
  (X x r * (X x' s)⁻¹) * (Y y s * (Y y' t)⁻¹) * (Z z t * (Z z' r)⁻¹)

variable {x x' y y' z z' : Word A V} {r s t : A}

lemma solo_first (hs : s ≠ 1) (ht : t ≠ 1)
    (e : C x x' y y' z z' 1 s t = 1) : False := by
  have eq := congrArg (fun u : Block V => u.2.2) e
  exact (z.2 ⟨t,ht⟩).property (by simpa [C,X,Y,Z,hs,ht] using eq)

lemma solo_second (hr : r ≠ 1) (ht : t ≠ 1)
    (e : C x x' y y' z z' r 1 t = 1) : False := by
  have eq := congrArg Prod.fst e
  exact (x.2 ⟨r,hr⟩).property (by simpa [C,X,Y,Z,hr,ht] using eq)

lemma solo_third (hr : r ≠ 1) (hs : s ≠ 1)
    (e : C x x' y y' z z' r s 1 = 1) : False := by
  have eq := congrArg (fun u : Block V => u.2.1) e
  exact (y.2 ⟨s,hs⟩).property (by simpa [C,X,Y,Z,hr,hs] using eq)

lemma align (a b : A) (e : ∀ r, C x x' y y' z z' r (a⁻¹*r) (b⁻¹*r) = 1) :
    a = 1 ∧ b = 1 := by
  by_cases ha : a = 1
  · refine ⟨ha, ?_⟩
    by_contra hb
    exact solo_third (x:=x) (x':=x') (y:=y) (y':=y') (z:=z) (z':=z') hb hb
      (by simpa only [ha,inv_one,one_mul,inv_mul_cancel] using e b)
  · exfalso
    by_cases hb : b = 1
    · exact solo_second (x:=x) (x':=x') (y:=y) (y':=y') (z:=z) (z':=z') ha ha
        (by simpa only [hb,inv_one,one_mul,inv_mul_cancel] using e a)
    · exact solo_first (x:=x) (x':=x') (y:=y) (y':=y') (z:=z) (z':=z')
        (inv_ne_one.mpr ha) (inv_ne_one.mpr hb) (by simpa only [mul_one] using e 1)

lemma decode (e : ∀ r, C x x' y y' z z' r r r = 1) :
    x = x' ∧ y = y' ∧ z = z' := by
  have e₁ := e 1
  simp [C,X,Y,Z,mul_inv_eq_one,Prod.ext_iff] at e₁
  have e₂ (t : Nonunit A) :
      x.2 t = x'.2 t ∧ y.2 t = y'.2 t ∧ z.2 t = z'.2 t := by
    have v := e t.val
    simp [C,X,Y,Z,mul_inv_eq_one,Prod.ext_iff,t.property] at v
    exact ⟨Subtype.ext v.1,Subtype.ext v.2.1,Subtype.ext v.2.2⟩
  exact ⟨Prod.ext e₁.2.1 (funext fun t => (e₂ t).1),
    Prod.ext e₁.2.2 (funext fun t => (e₂ t).2.1),
    Prod.ext e₁.1 (funext fun t => (e₂ t).2.2)⟩

end PowerCover.Axis
