import QuotientBaer.Steps
import QuotientBaer.Descent
import QuotientBaer.Separate

/-! Semilocality upgrades stalkwise countability to all ideals and
relation planes, without a bound on the lengths of the stalks. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


lemma local_ideal {x : R} (v : ∀ m : Ideal R, m.IsMaximal → ∃ s ∉ m, s*x ∈ I) :
    x ∈ I := by
  by_contra n
  let K := Submodule.comap (LinearMap.toSpanSingleton R R x) I
  have w : K ≠ ⊤ := by
    intro k
    have u : (1:R)*x ∈ I := (show (1:R) ∈ K by rw [k];trivial)
    rw [one_mul] at u
    exact n u
  obtain ⟨m,hm,t⟩ := Ideal.exists_le_maximal _ w
  obtain ⟨s,ns,h⟩ := v m hm
  exact ns (t h)

lemma all_ideals (d : RegularPowers R) (l : Arithmetic R)
    (f : (Gap.Maxs R).Finite) (I : Ideal R) : CG I := by
  classical
  letI := f.fintype
  choose y u v using fun m : Gap.Maxs R => Steps.cofinal m.property.1.isPrime
    (l m.val m.property.1) d I
  let c (p : (Gap.Maxs R) × ℕ) := y p.1 p.2
  have t : span R (Set.range c) = I := by
    apply le_antisymm (Submodule.span_le.mpr ?_)
    · intro x hx
      apply local_ideal
      intro m hm
      let m' : Gap.Maxs R := ⟨m,hm,True.intro,hm.isPrime.one_notMem⟩
      obtain ⟨n,s,ns,r,e⟩ := v m' x hx
      exact ⟨s,ns,by
        rw [e,mul_comm]
        exact Submodule.smul_mem _ r (subset_span (Set.mem_range_self (f := c) (m',n)))⟩
    rintro _ ⟨p,rfl⟩
    exact u _ _
  rw [←t]
  exact cg_span (Set.countable_range _)

lemma plane_small (g : ∀ I : Ideal R, CG I) (U : Submodule R (R × R)) : Size U ℵ₀ := by
  let p := LinearMap.fst R R R
  obtain ⟨x,t⟩ := g (U.map p)
  obtain ⟨y,s⟩ := g (vertical U)
  have h (i : ℕ) : ∃ z ∈ U, p z = x i := by
    change x i ∈ U.map p
    rw [←t]
    exact subset_span (Set.mem_range_self i)
  choose z hz l using h
  let K := span R (Set.range z)
  let r := LinearMap.inr R R R
  let H := K ⊔ Submodule.map r (vertical U)
  have a : K ≤ U := span_le.mpr (Set.range_subset_iff.mpr hz)
  have j : K.map p = U.map p := by
    rw [show K = span R (Set.range z) from rfl,map_span,←Set.range_comp,
      show p ∘ z = x from funext l,t]
  have b : H ≤ U := sup_le a (by
    rintro _ ⟨w,hw,rfl⟩
    exact hw)
  have v : H = U := by
    apply le_antisymm b
    intro w hw
    have k : p w ∈ K.map p := by rw [j]; exact ⟨w,hw,rfl⟩
    obtain ⟨u,hu,i⟩ := k
    have z : w-u = r (w.2-u.2) := Prod.ext (sub_eq_zero.mpr i.symm) rfl
    have q := U.sub_mem hw (a hu)
    rw [z] at q
    exact mem_sup.mpr ⟨u,hu,w-u,⟨w.2-u.2,q,z.symm⟩,add_sub_cancel _ _⟩
  rw [←v]
  exact union_size le_rfl (size_range _ _) (image_size (show Size (vertical U) ℵ₀ by
    rw [←s];exact size_range _ _) r)

end
end QuotientBaer
