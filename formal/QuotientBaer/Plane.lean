import QuotientBaer.Basics

/-! A primitive axis direction on a system of equations gives a scalar
solution, even when its primitive coordinate is the second one. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


def scaleSet (I : Ideal R) (U : Submodule R (R × R)) : Ideal R where
  carrier := {a | ∃ b : R, ∀ z ∈ U, a*z.2 - b*z.1 ∈ I}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨c,h⟩ ⟨d,k⟩
    exact ⟨c+d,fun z hz => by
      rw [add_mul,add_mul,add_sub_add_comm]
      exact I.add_mem (h _ hz) (k _ hz)⟩
  smul_mem' := by
    rintro r a ⟨b,h⟩
    exact ⟨r*b,fun z hz => by
      rw [smul_eq_mul,mul_assoc,mul_assoc,←mul_sub]
      exact I.mul_mem_left _ (h _ hz)⟩

lemma Consistent.propagate (c : Consistent I U) {z : R × R} (hz : z ∈ U)
    (p : a*z.2 - b*z.1 ∈ I) (n : ℕ) (r : R) (k : r*a^n = 0) : r*b^n * z.2 ∈ I := by
  induction n generalizing r with
  | zero => simp at k;simp [k]
  | succ n ih =>
    have e := ih (r*a) (by rw [mul_assoc,←pow_succ'];exact k)
    apply c _ (U.smul_mem (r*b^(n+1)) hz)
    change r*b^(n+1)*z.1 ∈ I
    rw [pow_succ,←mul_assoc,mul_assoc _ b]
    have d := I.sub_mem e (I.mul_mem_left (r*b^n) p)
    rw [mul_sub,mul_right_comm r a,mul_assoc (r*b^n) a,sub_sub_cancel] at d
    exact d

lemma Plane.solves (p : Plane R κ) (d : RegularPowers R) : Solves R κ := by
  intro I U k c
  have t : scaleSet I U = ⊤ := by
    by_contra n
    obtain ⟨m,hm,v⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨⟨a,b⟩,u,j⟩ := p U k m hm
    have g (z) (hz : z ∈ U) : a*z.2 - b*z.1 ∈ I := by
      have h := c _ (U.sub_mem (U.smul_mem a hz) (j z hz).1)
        (show a*z.1 - z.1*a ∈ I by rw [mul_comm,sub_self];exact I.zero_mem)
      rw [mul_comm b]
      exact h
    have am := v (show a ∈ scaleSet I U from ⟨b,g⟩)
    have nb : b ∉ m := u.resolve_left (not_not_intro am)
    obtain ⟨x,hx,n,w⟩ := kill_pow d hm.isPrime am
    have s : x*b^n ∈ scaleSet I U :=
      ⟨0,fun z hz => by rw [zero_mul,sub_zero];exact c.propagate hz (g z hz) n x w⟩
    exact nb (hm.isPrime.mem_of_pow_mem _ ((hm.isPrime.mem_or_mem (v s)).resolve_left hx.1))
  obtain ⟨b,g⟩ := (show (1:R) ∈ scaleSet I U by rw [t];trivial)
  exact ⟨b,fun z hz => by rw [mul_comm z.1];simpa using g _ hz⟩

end
end QuotientBaer
