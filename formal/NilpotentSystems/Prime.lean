import NilpotentSystems.Projection
import BiasSpectrum.PrimeQuotient

/-! Read one prime-order quotient of a central layer, extending the readout by zero elsewhere. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {G : Type} [Group G] {H : Subgroup G} {c d : ℕ}

lemma prime_read (A : Type) [AddCommGroup A] [Finite A] [Nontrivial A] :
    ∃ p : ℕ, p.Prime ∧ ∃ π : A →+ ZMod p, Function.Surjective π := by
  obtain ⟨L,hL,_⟩ := (eq_top_or_exists_le_coatom (⊥ : AddSubgroup A)).resolve_left bot_ne_top
  obtain ⟨hp,hc⟩ := BiasSpectrum.coatom_prime hL
  let e := (zmodAddCyclicAddEquiv hc).symm
  exact ⟨_,hp,e.toAddMonoidHom.comp (QuotientAddGroup.mk' L),
    e.surjective.comp (QuotientAddGroup.mk'_surjective L)⟩

lemma layer_start (hc : lowerCentralSeries G c = ⊥) (hn : H ≠ ⊥) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ c ∧ H ≤ layer G d ∧ ¬H ≤ layer G (d+1) := by
  have hl : ¬H ≤ layer G (c+1) := by simpa [layer,hc] using hn
  clear hc
  induction c with
  | zero => exact (hl le_top).elim
  | succ c ih =>
    by_cases h : H ≤ layer G (c+1)
    · exact ⟨c+1,by omega,le_rfl,h,hl⟩
    obtain ⟨d,hd,he,hf,hg⟩ := ih h
    exact ⟨d,hd,by omega,hf,hg⟩

lemma prime_step [Finite G] (hd : 1 ≤ d) (hh : H ≤ layer G d)
    (hn : ¬ H ≤ layer G (d+1)) :
    ∃ p : ℕ, p.Prime ∧ ∃ φ : G → ZMod p, Reads H φ ∧
      (∀ x ∈ layer G (d+1), φ x = 0) ∧ ∃ a ∈ H, φ a = 1 := by
  let L := (layer G (d+1)).subgroupOf H
  let π := QuotientGroup.mk' L
  have hL : L ≠ ⊤ := by
    intro e
    apply hn
    intro x hx
    exact (show (⟨x,hx⟩ : H) ∈ L by rw [e];exact mem_top _)
  letI : Nontrivial (H ⧸ L) := QuotientGroup.nontrivial_iff.mpr hL
  letI : CommGroup (H ⧸ L) := {
    (inferInstance : Group (H ⧸ L)) with
    mul_comm := by
      intro x y
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L x
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective L y
      rw [← commutatorElement_eq_one_iff_mul_comm,←map_commutatorElement]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact layer_anti (by omega : d+1 ≤ d+d)
        (layer_bracket G d d (commutator_mem_commutator (hh x.property) (hh y.property))) }
  obtain ⟨p,hp,η,ho⟩ := prime_read (Additive (H ⧸ L))
  let ψ (x : H) := η (Additive.ofMul (π x))
  let φ (x : G) := if hx : x ∈ H then ψ ⟨x,hx⟩ else 0
  refine ⟨p,hp,φ,?_,?_,?_⟩
  · intro a ha b hb
    simp only [φ,dif_pos ha,dif_pos hb,dif_pos (mul_mem ha hb),ψ]
    exact (congrArg (fun t => η (Additive.ofMul t)) (map_mul π ⟨a,ha⟩ ⟨b,hb⟩)).trans
      (map_add η _ _)
  · intro x hx
    by_cases h : x ∈ H
    · have he : π ⟨x,h⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      simp [φ,h,ψ,he]
    simp [φ,h]
  obtain ⟨u,hu⟩ := ho 1
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective L u.toMul
  refine ⟨a,a.property,?_⟩
  rw [show φ a = ψ a from dif_pos a.property]
  exact (congrArg (fun t => η (Additive.ofMul t)) ha).trans hu

end NilpotentSystems
