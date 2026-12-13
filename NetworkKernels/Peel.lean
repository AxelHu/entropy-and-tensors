import Mathlib.GroupTheory.Frattini

/-!
# Splitting a p-group at a normal-subgroup-preserving endomorphism

If the group is not abelian use a central commutator; otherwise use the
p-th power map, unless the group is already elementary abelian.
-/

namespace NetworkKernels
open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Elementary abelian; this predicate includes the trivial group. -/
def Elementary (p : ℕ) (G : Type*) [Group G] : Prop :=
  (∀ x y : G, x * y = y * x) ∧ ∀ x : G, x ^ p = 1

def Peel (f : G →* G) : Prop :=
  (∀ N : Subgroup G, N.Normal → ∀ x ∈ N, f x ∈ N) ∧
  (∃ x, f x ≠ 1) ∧ (∃ x, x ≠ 1 ∧ f x = 1)

private theorem by_commutator {a : G} (ha : a ∉ center G)
    (h : ∀ x : G, ⁅a,x⁆ ∈ center G) : ∃ f : G →* G, Peel f := by
  let f : G →* G := {
    toFun := fun x => ⁅a,x⁆
    map_one' := by simp [commutatorElement_def]
    map_mul' := by
      intro x y
      have hx := mem_center_iff.mp (h y) x
      calc
        ⁅a,x*y⁆ = ⁅a,x⁆ * (x * ⁅a,y⁆) * x⁻¹ := by
          simp only [commutatorElement_def]
          group
        _ = ⁅a,x⁆ * ⁅a,y⁆ := by rw [hx]; group }
  refine ⟨f,?_,?_,a,?_,?_⟩
  · intro N hN x hx
    exact N.mul_mem (hN.conj_mem x hx a) (N.inv_mem hx)
  · by_contra! he
    exact ha (mem_center_iff.mpr fun x => (commutatorElement_eq_one_iff_mul_comm.mp
      (show ⁅a,x⁆ = 1 from he x)).symm)
  · rintro rfl
    exact ha (center G).one_mem
  · exact commutatorElement_eq_one_iff_mul_comm.mpr rfl

variable {p : ℕ} [Fact p.Prime] [Finite G]

theorem peel (hg : IsPGroup p G) (ho : ¬Elementary p G) :
    ∃ f : G →* G, Peel f := by
  by_cases h : center G = ⊤
  · have hc : ∀ x y : G, x*y = y*x := fun x y =>
      mem_center_iff.mp (show y ∈ center G by rw [h]; exact mem_top _) x
    have hn : ∃ x : G, x ^ p ≠ 1 := by
      by_contra! he
      exact ho ⟨hc,he⟩
    let f : G →* G := {
      toFun := fun x => x ^ p
      map_one' := one_pow p
      map_mul' := fun x y => (show Commute x y from hc x y).mul_pow p }
    refine ⟨f,fun N _ x hx => N.pow_mem hx p,hn,?_⟩
    obtain ⟨x,hx⟩ := hn
    haveI : Nontrivial G := ⟨x ^ p, 1, hx⟩
    obtain ⟨n,hn',hcard⟩ := hg.nontrivial_iff_card.mp inferInstance
    letI := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card (G := G) p (by
      rw [hcard]; exact dvd_pow_self _ hn'.ne')
    refine ⟨a,?_,show a ^ p = 1 from ha ▸ pow_orderOf_eq_one a⟩
    rintro rfl
    rw [orderOf_one] at ha
    exact (Fact.out : Nat.Prime p).ne_one ha.symm
  · haveI : Nontrivial (G ⧸ center G) := QuotientGroup.nontrivial_iff.mpr h
    have hq := hg.of_surjective _ (QuotientGroup.mk'_surjective (center G))
    haveI := hq.center_nontrivial
    obtain ⟨z,hz⟩ := exists_ne (1 : center (G ⧸ center G))
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (center G) z.val
    apply by_commutator (a := a)
    · intro hmem
      apply hz
      apply Subtype.ext
      rw [← ha]
      exact (QuotientGroup.eq_one_iff a).mpr hmem
    · intro x
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' (center G) ⁅a,x⁆ = 1
      rw [map_commutatorElement,ha]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_center_iff.mp z.property _).symm

end NetworkKernels
