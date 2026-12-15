import NilpotentSystems.ConjugacyCode
import NilpotentSystems.Six

/-! The actual conjugacy map in a stabilizer quotient, not merely a law-equivalent system. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {G : Type} [Group G] {a : G} {c n : ℕ}

lemma Safe.read (hs : Safe a) (K : Subgroup G) :
    ∃ (A : Type) (_ : AddCommGroup A) (φ : G → A),
      Reads (hull a) φ ∧ ∀ x ∈ hull a, φ x = 0 ↔ x ∈ K := by
  letI := envelope hs
  let L := K.subgroupOf (hull a)
  let π := QuotientGroup.mk' L
  let φ (x : G) := if h : x ∈ hull a then Additive.ofMul (π ⟨x,h⟩) else 0
  refine ⟨Additive (hull a ⧸ L),inferInstance,φ,?_,?_⟩
  · intro x hx y hy
    rw [show φ (x*y) = _ from dif_pos (mul_mem hx hy),show φ x = _ from dif_pos hx,
      show φ y = _ from dif_pos hy]
    exact congrArg Additive.ofMul (map_mul π ⟨x,hx⟩ ⟨y,hy⟩)
  intro x hx
  rw [show φ x = _ from dif_pos hx]
  exact QuotientGroup.eq_one_iff (N:=L) (⟨x,hx⟩ : hull a)

lemma hull_conj (a g : G) : g*a*g⁻¹ ∈ hull a :=
  (inferInstance : (hull a).Normal).conj_mem _ (hull_mem a) _

lemma Safe.code (hs : Safe a) (hc : lowerCentralSeries G (n+c) = ⊥)
    (ha : a ∈ layer G n) (K : Subgroup G) :
    ∃ (A : Type) (_ : AddCommGroup A) (φ : G → A) (P : Base G → A),
      Reads (hull a) φ ∧ (∀ x ∈ hull a, φ x = 0 ↔ x ∈ K) ∧
      (∀ g, P (ab g) = φ (g*a*g⁻¹)) ∧ Poly c P := by
  obtain ⟨A,t,φ,hr,hk⟩ := hs.read K
  let s := Function.surjInv (ab_surj (G:=G))
  let P (v : Base G) := φ (s v * a * (s v)⁻¹)
  have he (g : G) : P (ab g) = φ (g*a*g⁻¹) :=
    congrArg φ (hs.at (Function.surjInv_eq ab_surj _))
  exact ⟨A,t,φ,P,hr,hk,he,orbit_degree hc ha (hull_mem _) hr he⟩

lemma base_uniform [Fintype G] [Fintype (Base G)] (f : Base G → ℝ) :
    (𝔼 g : G, f (ab g)) = 𝔼 v, f v := by
  letI : Fintype (Abelianization G) := Fintype.ofSurjective _ (show
    Function.Surjective (Abelianization.of (G:=G)) from
      QuotientGroup.mk'_surjective (_root_.commutator G))
  have h : Haar ⊤ (Abelianization.of (G:=G)) :=
    Haar.surjection (QuotientGroup.mk'_surjective (_root_.commutator G))
  exact (h.uniform (fun t => f (Additive.ofMul t))).trans
    (Fintype.expect_equiv Additive.ofMul _ _ (fun _ => rfl))

end NilpotentSystems
