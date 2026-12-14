import QuotientBaer.Detection

/-! The bottom step of the hierarchy: all principal tests already
control all finite tests. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


def pairIdeal (m : Ideal R) (x y : R) : Ideal R where
  carrier := {t | ∃ a ∈ m, ∃ b ∈ m, t = a*x+b*y}
  zero_mem' := ⟨0,m.zero_mem,0,m.zero_mem,by simp⟩
  add_mem' := by
    rintro z w ⟨a,p,b,q,rfl⟩ ⟨c,k,d,g,rfl⟩
    exact ⟨_,m.add_mem p k,_,m.add_mem q g,by ring⟩
  smul_mem' := by
    rintro r z ⟨a,p,b,q,rfl⟩
    exact ⟨r*a,m.mul_mem_left _ p,r*b,m.mul_mem_left _ q,by rw [smul_eq_mul];ring⟩

lemma Solves.arithmetic_one (h : Solves R 1) : Arithmetic R := by
  intro m hm x y
  by_cases d : CountableCorner.Div m y x
  · exact Or.inr d
  let I := pairIdeal m x y
  let W := R ∙ (x,y)
  have c : Consistent I W := by
    intro z hz
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rintro ⟨a,p,b,q,v⟩
    change r*x=a*x+b*y at v
    have k : r ∈ m := by
      by_contra n
      apply d
      exact ⟨r-a,fun g => n (by simpa using m.add_mem g p),b,
        by rw [sub_mul,v,mul_comm y];ring⟩
    exact ⟨0,m.zero_mem,r,k,by simp⟩
  obtain ⟨t,u⟩ := h I W ⟨_,(mk_singleton _).le,rfl⟩ c
  obtain ⟨a,p,b,q,j⟩ := u (x,y) (Submodule.mem_span_singleton_self _)
  change y-x*t=a*x+b*y at j
  exact Or.inl ⟨1-b,minus hm.isPrime q,t+a,by linear_combination j⟩

lemma finite_planes (l : Arithmetic R) (k : κ < ℵ₀) : Plane R κ := by
  rintro U ⟨s,g,u⟩
  have h : U.FG := Submodule.fg_def.mpr ⟨s,Set.finite_coe_iff.mp
    (lt_aleph0_iff_finite.mp (g.trans_lt k)),u⟩
  haveI : Module.FinitePresentation R ((R × R) ⧸ U) :=
    Module.finitePresentation_of_surjective _ U.mkQ_surjective (by rw [ker_mkQ];exact h)
  exact good (split_image _ (arithmetical_split (fun _ : Bool => U.mkQ) l
    (fun _ => U.mkQ_surjective)))

theorem principal (R : Type u) [CommRing R] :
    AllSI R 1 ↔ RegularPowers R ∧ Arithmetic R := by
  rw [criterion]
  exact ⟨fun h => ⟨h.unit_test le_rfl,h.arithmetic_one⟩,
    fun u => (finite_planes u.2 one_lt_aleph0).solves u.1⟩

theorem finite_tests (a : 1 ≤ κ) (b : κ < ℵ₀) :
    AllSI R κ ↔ AllSI R 1 := by
  constructor
  · exact fun v => (criterion R _).mpr (((criterion R _).mp v).mono a)
  intro h
  obtain ⟨d,l⟩ := (principal R).mp h
  exact (criterion R _).mpr ((finite_planes l b).solves d)

#print axioms principal
#print axioms finite_tests
end
end QuotientBaer
