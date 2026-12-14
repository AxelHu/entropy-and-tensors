import CountableCorner.Order
import CountableCorner.Dots

/-! Isolate the nil direction at one non-field germ. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}

lemma needle (d : RegularPowers R) (f : (Bad R).Finite) (hm : m.IsMaximal) (hp : p ∈ m) :
    ∃ q : R, q ∈ nilradical R ∧ Div m q p ∧ Div m p q ∧
      ∀ n : Ideal R, n.IsMaximal → n ≠ m → GermZero n q := by
  obtain ⟨e,u,v⟩ := nil_patch d hm.isPrime hp
  obtain ⟨a,g,b⟩ := shrink d hm f (fun _ l => l.1)
  have z := (nilradical R).mul_mem_left a v
  refine ⟨a*(e*p),z,⟨a*e,hm.isPrime.mul_notMem g.1 u.1,by rw [mul_assoc]⟩,
    ⟨1,hm.isPrime.one_notMem,by rw [one_mul];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩,?_⟩
  intro n hn ne
  by_cases h : FieldAt n
  · exact h _ (nil_small hn.isPrime z)
  exact ⟨1-a,minus hn.isPrime (b _ ⟨hn,h,hn.isPrime.one_notMem⟩ ne),
    by rw [←mul_assoc,sub_mul,one_mul,g.2,sub_self,zero_mul]⟩

lemma germs_zero_of_mul {x y : R} (g : GermZero m x) (u : Div m x y) (hm : m.IsPrime) :
    GermZero m y := Belongs.lift (I := ⊥) (x := x) g hm u

lemma ordered (d : RegularPowers R) (hm : m.IsPrime) (hp : p ∈ m)
    (u : ∀ r ∈ m, Div m p r) : OrderAt m p := by
  obtain ⟨e,u',i,k⟩ := kill_pow d hm hp
  exact ⟨hm,u,i,e,u'.1,k⟩

end
end CountableCorner
