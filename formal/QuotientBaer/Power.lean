import QuotientBaer.Basics

/-! The quotient inverting a power chain up to torsion is already
detected by a one-generator Baer test. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


def torsion (a : R) : Ideal R where
  carrier := {x | ∃ n : ℕ, a^n*x = 0}
  zero_mem' := ⟨0,mul_zero _⟩
  add_mem' := by
    rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j,by rw [pow_add,mul_add,mul_right_comm,hi,zero_mul,mul_assoc,hj,mul_zero,add_zero]⟩
  smul_mem' := by
    rintro r x ⟨n,h⟩
    exact ⟨n,by rw [smul_eq_mul,mul_left_comm,h,mul_zero]⟩

lemma Solves.unit_test (h : Solves R κ) (k : 1 ≤ κ) : RegularPowers R := by
  intro a
  let s := ({(a,(1:R))} : Set (R × R))
  have c : Consistent (torsion a) (span R s) := by
    intro z hz
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
    rintro ⟨n,e⟩
    change a^n*(t*a) = 0 at e
    exact ⟨n+1,by rw [Prod.smul_snd,smul_eq_mul,mul_one,pow_succ,mul_assoc,mul_comm a t];exact e⟩
  obtain ⟨t,q⟩ := h _ _ ⟨s,by unfold s;rw [Cardinal.mk_singleton];exact k,rfl⟩ c
  obtain ⟨n,d⟩ := q (a,1) (subset_span (Set.mem_singleton _))
  change a^n * (1-a*t) = 0 at d
  rw [mul_sub,mul_one,sub_eq_zero,←mul_assoc,←pow_succ] at d
  exact ⟨n,t,d⟩

lemma Solves.powers (h : Solves R κ) (k : ℵ₀ ≤ κ) : RegularPowers R :=
  h.unit_test (one_le_aleph0.trans k)

end
end QuotientBaer
