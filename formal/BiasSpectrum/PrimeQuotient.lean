import BiasSpectrum.Stabilizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! A prime-order quotient above the kernel of any nontrivial character. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section
open scoped Classical


variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A]
  {p N : ℕ}

omit [Fintype A] in
lemma coatom_prime {L : AddSubgroup A} (hL : IsCoatom L) :
    Nat.Prime (Nat.card (A ⧸ L)) ∧ IsAddCyclic (A ⧸ L) := by
  haveI : Nontrivial (A ⧸ L) := QuotientAddGroup.nontrivial_iff.mpr hL.1
  haveI : IsSimpleAddGroup (A ⧸ L) := by
    constructor
    intro K _
    let π := QuotientAddGroup.mk' L
    have he : AddSubgroup.comap π ⊥ = L := QuotientAddGroup.ker_mk' L
    have hi := AddSubgroup.comap_injective (QuotientAddGroup.mk'_surjective L)
    have hh : L ≤ K.comap π := he.symm.le.trans (show AddSubgroup.comap π ⊥ ≤ K.comap π from
      AddSubgroup.comap_mono bot_le)
    rcases hh.eq_or_lt with e|e
    · exact Or.inl (hi (e.symm.trans he.symm))
    · exact Or.inr (hi ((hL.lt_iff.mp e).trans (AddSubgroup.comap_top π).symm))
  exact ⟨IsSimpleAddGroup.prime_card,IsSimpleAddGroup.isAddCyclic⟩

def charKernel (ψ : AddChar A ℂ) : AddSubgroup A where
  carrier := {x | ψ x = 1}
  zero_mem' := ψ.map_zero_eq_one
  add_mem' := fun {x y} hx hy => by
    change ψ (x+y) = 1
    rw [ψ.map_add_eq_mul,show ψ x = 1 from hx,show ψ y = 1 from hy,one_mul]
  neg_mem' := fun {x} hx => by
    change ψ (-x) = 1
    rw [ψ.map_neg_eq_inv,show ψ x = 1 from hx,inv_one]

theorem prime_quotient (ψ : AddChar A ℂ) (hne : ψ ≠ 0) (ann : ∀ x : A, N • x = 0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ∃ π : A →+ ZMod p, Function.Surjective π ∧
      ∀ x, ψ x = 1 → π x = 0 := by
  have h : charKernel ψ ≠ ⊤ := by
    intro he;apply hne;ext x
    exact (show x ∈ charKernel ψ by rw [he];exact AddSubgroup.mem_top _)
  obtain ⟨L,hL,hk⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
  obtain ⟨hp,hc⟩ := coatom_prime hL
  let p := Nat.card (A ⧸ L)
  let e := (zmodAddCyclicAddEquiv hc).symm
  let π : A →+ ZMod p := e.toAddMonoidHom.comp (QuotientAddGroup.mk' L)
  have hπ : Function.Surjective π := e.surjective.comp (QuotientAddGroup.mk'_surjective L)
  refine ⟨p,hp,?_,π,hπ,?_⟩
  · obtain ⟨x,hx⟩ := hπ 1
    rw [←ZMod.natCast_eq_zero_iff,←Nat.smul_one_eq_cast,←hx,←map_nsmul,ann,map_zero]
  · intro x hx
    exact (congrArg e ((QuotientAddGroup.eq_zero_iff x).mpr (hk hx))).trans (map_zero e)

theorem ker_length [Fintype B] [Nontrivial B] {π : A →+ B} (hπ : Function.Surjective π)
    (L : AddSubgroup A) (he : L = π.ker) :
    primeLength (Fintype.card L) < primeLength (Fintype.card A) := by
  have hd := AddSubgroup.card_dvd_of_le (le_top : L ≤ ⊤)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hd
  apply length_strict (by simpa using hd)
  apply Fintype.card_lt_of_injective_not_surjective _ (Subtype.val_injective (p:=fun x => x ∈ L))
  intro ha
  obtain ⟨b,hb⟩ := exists_ne (0:B)
  obtain ⟨x,rfl⟩ := hπ b
  obtain ⟨x,rfl⟩ := ha x
  exact hb (show x.val ∈ π.ker from he ▸ x.property)

omit [Fintype A] in
lemma character_quotient_bias {U : Type} [AddCommGroup U] [Fintype U]
    {m : U → U → U} {f : U → A} (hm : Switch m) (h : LinearAt m f)
    (ψ : AddChar A ℂ) (π : A →+ B) (hk : ∀ a, ψ a = 1 → π a = 0)
    (χ : AddChar B ℂ) : bias ψ f ≤ bias χ (fun x => π (f x)) := by
  have he : ∀ x, fiber h ψ x = 0 → fiber h (χ.compAddMonoidHom π) x = 0 := by
    intro x hx
    ext y
    change χ (π (f (m x y))) = 1
    rw [hk (f (m x y)) (DFunLike.congr_fun hx y),χ.map_zero_eq_one]
  rw [show bias χ (fun x => π (f x)) = bias (χ.compAddMonoidHom π) f from rfl]
  rw [bias,bias,mean_fiber hm h,mean_fiber hm h,Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,norm_div,
    Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,he x (Finset.mem_filter.mp hx).2⟩)

#print axioms prime_quotient

end
end BiasSpectrum
