import QuotientBaer.SolveBalls

/-! At a zero-dimensional point the germ ring is a quotient. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}

namespace Stalk
abbrev nulls (p : m.IsPrime) : Ideal R := vanished m p R
abbrev S (p : m.IsPrime) := R ⧸ nulls p
abbrev q (p : m.IsPrime) : R →+* S p := Ideal.Quotient.mk (nulls p)
variable {p : m.IsPrime}

lemma equal {x y : R} : q p x = q p y ↔ ∃ s ∉ m, s*x=s*y := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change (∃ s ∉ m,s*(x-y)=0) ↔ _
  simp only [mul_sub,sub_eq_zero]

lemma eq_off (d : RegularPowers R) {x y : R} (u : q p x = q p y) :
    ∃ s, Off m s ∧ s*x=s*y := by
  obtain ⟨s,n,w⟩ := equal.mp u
  obtain ⟨a,k,t,ht⟩ := patch d p n
  exact ⟨a,k,by rw [ht,mul_comm s,mul_assoc,w,mul_assoc]⟩

lemma unit (d : RegularPowers R) (p : m.IsPrime) (h : a ∉ m) : IsUnit (q p a) := by
  obtain ⟨e,u,b,hb⟩ := patch d p h
  refine isUnit_iff_exists_inv.mpr ⟨q p b,?_⟩
  rw [←map_mul,←hb,←map_one (q p)]
  exact equal.mpr ⟨e,u.1,by rw [u.2,mul_one]⟩

lemma divide (d : RegularPowers R) (p : m.IsPrime) (h : CountableCorner.Div m a b) :
    q p a ∣ q p b := by
  obtain ⟨e,u,t,w⟩ := patch_dvd d p h
  refine ⟨q p t,?_⟩
  rw [←map_mul]
  exact equal.mpr ⟨e,u.1,by rw [←w,←mul_assoc,u.2]⟩

lemma chain (d : RegularPowers R) (p : m.IsPrime) (l : ChainAt m) : Chain (S p) := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (l a b).imp (divide d p) (divide d p)
  intro x u
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : a ∈ m := Classical.byContradiction fun n => u (unit d p n)
  obtain ⟨e,w,n,t⟩ := kill_pow d p h
  exact ⟨n,by rw [←map_pow];exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨e,w.1,t⟩⟩

lemma nearby (d : RegularPowers R) (p : m.IsPrime) {x : R} :
    q p x ∈ Ideal.map (q p) I ↔ ∃ e, Off m e ∧ e*x ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective (q p) Ideal.Quotient.mk_surjective]
  constructor
  · rintro ⟨y,hy,v⟩
    obtain ⟨e,w,t⟩ := eq_off d v
    exact ⟨e,w,by rw [←t];exact I.mul_mem_left _ hy⟩
  rintro ⟨e,w,v⟩
  exact ⟨_,v,equal.mpr ⟨e,w.1,by rw [←mul_assoc,w.2]⟩⟩
end Stalk
end
end QuotientBaer
