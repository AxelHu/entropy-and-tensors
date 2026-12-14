import BiasSpectrum.Sampling
import BiasSpectrum.Threshold

/-! Exact last stage of the distribution space over an arbitrary
fixed finite abelian target. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]


variable [Nonempty κ] [Fintype A] {d : ℕ}

theorem independent_mem : independent ∈ laws κ A := by
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  let ann := fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero)
  let M := Base.entry κ ann
  let f : (∀ t : Slot κ, Base.group A t) →+ A := packHom M.P (fun _ _ => rfl)
  have hs : Function.Surjective f := by
    intro a
    let b : Base.group A (full κ) := ⟨a,by simp [Base.group]⟩
    refine ⟨Pi.single (full κ) b,?_⟩
    change ((Pi.single (full κ) b : ∀ t, Base.group A t) (full κ)).val = a
    rw [Pi.single_eq_same]
  rw [← law_surjection f hs]
  exact M.center_realizable

omit [Fintype A] [Nonempty κ] in
lemma laws_normalized {μ : Law A} (hμ : μ ∈ laws κ A) : μ 0 = 1 := by
  have h : genuine κ A ⊆ {ν : Law A | ν 0 = 1} := by
    rintro _ ⟨X,f,_,rfl⟩
    exact law_zero f
  exact closure_minimal h (isClosed_eq (continuous_apply _) continuous_const) hμ

omit [Nonempty κ] in
lemma stabilizer_length_top {μ : Law A} (hμ : μ ∈ laws κ A) :
    primeLength (Nat.card A) ≤ primeLength (Nat.card (stabilizer μ)) ↔ μ = independent := by
  have he : Nat.card (⊤ : AddSubgroup A) = Nat.card A := by simp
  constructor
  · intro h
    have ht : stabilizer μ = ⊤ := by
      by_contra hn
      have hs : Nat.card (stabilizer μ) < Nat.card A := by
        have he : ¬Function.Surjective (stabilizer μ).subtype := by
          intro hh
          apply hn
          apply top_unique
          intro a _
          obtain ⟨b,rfl⟩ := hh a
          exact b.property
        rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective he
      have hd := AddSubgroup.card_dvd_of_le (le_top : stabilizer μ ≤ ⊤)
      rw [he] at hd
      exact h.not_gt (length_strict hd hs)
    funext χ
    rw [independent_apply]
    by_cases e : χ = 0
    · subst χ;simpa using laws_normalized hμ
    rw [if_neg e]
    by_contra hn
    apply e;ext a
    exact (show a ∈ stabilizer μ by rw [ht];exact AddSubgroup.mem_top _) χ hn
  · rintro rfl
    have ht : stabilizer (independent (U:=A)) = ⊤ := by
      apply top_unique
      intro a _ χ h
      by_cases e : χ = 0
      · subst χ;rfl
      · exact (h (by simp [independent_apply,e])).elim
    rw [ht,he]

theorem laws_last (h : FieldInverse κ) (hk : Fintype.card κ = d+2) :
    stage (laws κ A) (ω^(d:Rank)*(primeLength (Nat.card A) : Rank)) = {independent} := by
  rw [stabilizer_formula h hk]
  apply Subset.antisymm
  · exact fun μ hμ => (stabilizer_length_top hμ.1).mp hμ.2
  · exact singleton_subset_iff.mpr ⟨independent_mem,(stabilizer_length_top
      (show independent ∈ laws κ A from independent_mem)).mpr rfl⟩

#print axioms laws_last

end
end BiasSpectrum
