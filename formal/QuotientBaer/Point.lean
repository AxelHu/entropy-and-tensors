import QuotientBaer.Stalk
import Mathlib.Data.Nat.Pairing

/-! At a P-point simultaneous equations, including all pairwise
compatibilities, lift to one clopen. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}

namespace Stalk
variable {x y : R} {p : m.IsPrime}

lemma cut {s t : R} (hs : Off m s) (ht : Off m t) (p : m.IsPrime) : Off m (s*t) :=
  ⟨p.mul_notMem hs.1 ht.1,by rw [mul_mul_mul_comm,hs.2,ht.2]⟩

lemma local_pair (d : RegularPowers R)
    (u : q p a ∣ q p b ∧ q p b * q p x = q p b * q p y) :
    ∃ e, Off m e ∧ (e*a ∣ e*b ∧ e*b*x=e*b*y) := by
  obtain ⟨⟨s,h⟩,v⟩ := u
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [←map_mul] at h
  rw [←map_mul,←map_mul] at v
  obtain ⟨e,t,w⟩ := eq_off d h
  obtain ⟨f,l,j⟩ := eq_off d v
  refine ⟨e*f,cut t l p,⟨r,?_⟩,?_⟩
  · rw [mul_comm e f,mul_assoc,w,mul_assoc,mul_assoc]
  rw [mul_assoc,mul_assoc,mul_assoc,j,mul_assoc]

lemma get (d : RegularPowers R) (u : Agrees (q p a) (q p b) (q p x) (q p y)) :
    ∃ e, Off m e ∧ Agrees (e*a) (e*b) x y := by
  rcases u with z|z
  · obtain ⟨e,v,w⟩ := local_pair d z
    exact ⟨e,v,.inl w⟩
  obtain ⟨e,v,w⟩ := local_pair d z
  exact ⟨e,v,.inr w⟩

lemma scale (u : Agrees a b x y) (e : R) : Agrees (e*a) (e*b) x y := by
  rcases u with ⟨d,w⟩|⟨d,w⟩
  · exact Or.inl ⟨mul_dvd_mul_left _ d,by rw [mul_assoc,w,mul_assoc]⟩
  exact Or.inr ⟨mul_dvd_mul_left _ d,by rw [mul_assoc,w,mul_assoc]⟩

lemma lift_fixer (d : RegularPowers R) (p : m.IsPrime) (w : PPoint m)
    (b : Fixer R) : Fixer (S p) := by
  intro a x l
  choose A hA using fun i => Ideal.Quotient.mk_surjective (a i)
  choose X hX using fun i => Ideal.Quotient.mk_surjective (x i)
  have v (i j) : Agrees (q p (A i)) (q p (A j)) (q p (X i)) (q p (X j)) := by
    simpa only [hA,hX,q] using l i j
  choose e he u using fun i j => get d (v i j)
  obtain ⟨r,n,t⟩ := w (fun i => e (Nat.unpair i).1 (Nat.unpair i).2) (fun _ => he _ _)
  have c (i j) : Agrees (r * A i) (r * A j) (X i) (X j) := by
    have h : e i j * r = r := by simpa using t (Nat.pair i j)
    have f := scale (u i j) r
    rw [←mul_assoc,←mul_assoc,mul_comm r (e i j),h] at f
    exact f
  obtain ⟨s,g⟩ := b _ _ c
  refine ⟨q p s,fun i => ?_⟩
  rw [←hA,←hX]
  change q p _ * q p _ = q p _ * q p _
  rw [←map_mul,←map_mul]
  exact equal.mpr ⟨r,n.1,by rw [←mul_assoc,←mul_assoc,g]⟩

end Stalk
end
end QuotientBaer
