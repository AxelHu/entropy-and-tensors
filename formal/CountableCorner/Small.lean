import CountableCorner.Baer
import Mathlib.RingTheory.Nilpotent.Lemmas

/-! A global intrinsic condition: countable self-injectivity and a
principal nilradical with finitely many subideals. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {U : Submodule R (R × R)}


def NilIdeals (R : Type u) [CommRing R] := {I : Ideal R | I ≤ nilradical R}

structure Intrinsic (R : Type u) [CommRing R] : Prop where
  extend : Baer R
  generated : ∃ p : R, Ideal.span {p} = nilradical R
  small : (NilIdeals R).Finite

lemma Baer.divides (h : Baer R) {a b : R} (d : ∀ r, r*a = 0 → r*b = 0) : a ∣ b := by
  let V := R ∙ (a,b)
  have g : GraphLike V := by
    intro z hz
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
    exact d r
  obtain ⟨t,l⟩ := h V (cg_span (Set.countable_singleton _)) g
  exact ⟨t,(l (a,b) (mem_span_singleton_self _)).symm⟩

def cut (a : R) : Ideal R where
  carrier := {x | x ∈ nilradical R ∧ x*a = 0}
  zero_mem' := ⟨Ideal.zero_mem _,zero_mul _⟩
  add_mem' := fun x y => ⟨(nilradical R).add_mem x.1 y.1,
    by rw [add_mul,x.2,y.2,zero_add]⟩
  smul_mem' := fun r _ x => ⟨(nilradical R).smul_mem r x.1,
    by rw [smul_eq_mul,mul_assoc,x.2,mul_zero]⟩

lemma Intrinsic.powers (h : Intrinsic R) : RegularPowers R := by
  intro a
  have k : Set.MapsTo (fun n : ℕ => cut (a^n)) Set.univ (NilIdeals R) :=
    fun _ _ _ t => t.1
  obtain ⟨x,_,y,_,ne,eq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo k h.small
  obtain ⟨i,j,u,g⟩ : ∃ i j : ℕ, i < j ∧ cut (a^i) = cut (a^j) := by
    rcases ne.lt_or_gt with l|l
    · exact ⟨x,y,l,eq⟩
    exact ⟨y,x,l,eq.symm⟩
  refine ⟨i+1,h.extend.divides (fun r z => ?_)⟩
  have n : r*a ∈ nilradical R := by
    apply mem_nilradical.mpr
    exact ⟨i+1+1,by rw [mul_pow,pow_succ r, mul_assoc,z,mul_zero]⟩
  have b : r*a ∈ cut (a^j) := by
    obtain ⟨t,ht⟩ := pow_dvd_pow a (show i+1 ≤ j by omega)
    exact ⟨n,by rw [ht,←mul_assoc,mul_assoc r,←pow_succ',z,zero_mul]⟩
  rw [←g] at b
  rw [pow_succ',←mul_assoc]
  exact b.2

end
end CountableCorner
