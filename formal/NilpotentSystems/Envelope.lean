import NilpotentSystems.Layer

/-! An element commuting with the derived subgroup has abelian normal closure. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {G : Type} [Group G] {a : G}

abbrev hull (a : G) : Subgroup G := normalClosure {a}

def Safe (a : G) := a ∈ Subgroup.centralizer (lowerCentralSeries G 1 : Set G)

lemma hull_mem (a : G) : a ∈ hull a := subset_normalClosure (Set.mem_singleton _)

lemma Safe.encloses (h : Safe a) :
    hull a ≤ Subgroup.centralizer (lowerCentralSeries G 1 : Set G) :=
  normalClosure_le_normal (Set.singleton_subset_iff.mpr h)

lemma Safe.central (h : Safe a) :
    a ∈ Subgroup.centralizer (hull a : Set G) := by
  have hh : hull a ≤ Subgroup.centralizer {a} := by
    apply (Subgroup.closure_le _).mpr
    intro b hb
    obtain ⟨c,hc,e⟩ := mem_conjugatesOfSet_iff.mp hb
    have hc' : c = a := hc
    subst c
    obtain ⟨g,rfl⟩ := isConj_iff.mp e
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    have hx' : x = a := hx
    subst x
    have ht : ⁅g,a⁆ ∈ lowerCentralSeries G 1 :=
      commutator_mem_commutator (mem_top _) (mem_top _)
    have he := Subgroup.mem_centralizer_iff.mp h _ ht
    rw [show g*a*g⁻¹ = ⁅g,a⁆*a by simp [commutatorElement_def]]
    rw [←mul_assoc,he]
  exact Subgroup.mem_centralizer_iff.mpr fun b hb =>
    (Subgroup.mem_centralizer_iff.mp (hh hb) _ (Set.mem_singleton _)).symm

lemma Safe.abelian (h : Safe a) : ⁅hull a,hull a⁆ = ⊥ :=
  commutator_eq_bot_iff_le_centralizer.mpr
    (normalClosure_le_normal (Set.singleton_subset_iff.mpr h.central))

abbrev envelope (h : Safe a) : CommGroup (hull a) where
  mul_comm x y := Subtype.ext (Subgroup.mem_centralizer_iff.mp
    (commutator_eq_bot_iff_le_centralizer.mp h.abelian y.property) _ x.property)

end NilpotentSystems
