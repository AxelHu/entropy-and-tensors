import QuotientBaer.Spread

/-! A single-ring test for countable self-injectivity of every quotient. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


theorem assemble (d : RegularPowers R) (b : Paste R) (f : (Bad R).Finite)
    (pt : ∀ m : Ideal R, ∀ p : m.IsMaximal, ¬FieldAt m →
      PPoint m ∧ Solves (Stalk.S p.isPrime) ℵ₀) :
    Solves R ℵ₀ := by
  intro I U g c
  have z : scaleSet I U = ⊤ := by
    by_contra n
    obtain ⟨m,hm,k⟩ := Ideal.exists_le_maximal _ n
    by_cases j : FieldAt m
    · obtain ⟨e,u,t⟩ := shrink d hm f (fun _ v => v.1)
      have r : RegularOn e := by
        apply regular_off e u.2
        intro y hy ey
        by_contra w
        exact ey (t y ⟨hy,w,hy.isPrime.one_notMem⟩ (fun i => w (i.symm ▸ j)))
      exact u.1 (k (regular r b (cg_size g) c))
    obtain ⟨w,y⟩ := pt m hm j
    exact Stalk.spread d hm.isPrime w y g c k
  obtain ⟨a,t⟩ := (show (1:R) ∈ scaleSet I U by rw [z];trivial)
  exact ⟨a,fun u h => by rw [mul_comm u.1];simpa using t _ h⟩

theorem characterize (R : Type u) [CommRing R] :
    AllSI R ℵ₀ ↔ CountablySelfInjective R ∧ RegularPowers R ∧
      Arithmetic R ∧ (Bad R).Finite := by
  rw [criterion]
  refine ⟨fun h => ⟨baer_iff.mp h.baer,h.powers le_rfl,h.arithmetic le_rfl,h.islands⟩,?_⟩
  rintro ⟨s,d,l,f⟩
  have b := baer_iff.mpr s
  apply assemble d b.paste f
  intro m hm k
  have p := b.point d f hm k
  have a := Stalk.chain d hm.isPrime (l m hm)
  exact ⟨p,a.solve (a.sphere (Stalk.lift_fixer d hm.isPrime p (fix_of_baer b)))⟩

theorem topological (R : Type u) [CommRing R] :
    AllSI R ℵ₀ ↔ RegularPowers R ∧ Arithmetic R ∧ Paste R ∧ (Bad R).Finite ∧
      ∀ m : Ideal R, ∀ h : m.IsMaximal, ¬FieldAt m →
        PPoint m ∧ Spherical (Stalk.S h.isPrime) := by
  rw [criterion]
  constructor
  · intro s
    have d := s.powers le_rfl
    have a := s.arithmetic le_rfl
    refine ⟨d,a,s.paste,s.islands,?_⟩
    intro m hm k
    have p := s.baer.point d s.islands hm k
    exact ⟨p,(Stalk.chain d hm.isPrime (a m hm)).sphere
      (Stalk.lift_fixer d hm.isPrime p (fix_of_baer s.baer))⟩
  rintro ⟨d,a,b,f,k⟩
  apply assemble d b f
  intro m hm j
  exact ⟨(k m hm j).1,(Stalk.chain d hm.isPrime (a m hm)).solve (k m hm j).2⟩

theorem higher (R : Type u) [CommRing R] :
    Universal R ↔ CountablySelfInjective R ∧ RegularPowers R ∧
      Arithmetic R ∧ (Gap.Maxs R).Finite := by
  rw [←universal,jump,characterize]
  refine ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩,?_⟩
  rintro ⟨b,d,l,f⟩
  exact ⟨⟨b,d,l,f.subset fun _ k => ⟨k.1,True.intro,k.2.2⟩⟩,f⟩

#print axioms characterize
#print axioms topological
#print axioms higher
end
end QuotientBaer
