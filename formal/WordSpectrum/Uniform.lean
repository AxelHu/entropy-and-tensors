import WordSpectrum.Stability

/-! Independent uniform output is a limit even within the restricted operator image. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d : ℕ} {c : Symbol (d+2)} {A : Type} [AddCommGroup A] [Fintype A]

lemma full_stabilizer : stabilizer (independent : Law A) = ⊤ := by
  apply top_unique
  intro x _ χ hχ
  by_cases h : χ = 0
  · simp [h]
  exact (hχ (by simp [independent_apply,h])).elim

omit [Fintype A] in
lemma output_one (c : Symbol (d+2)) : (1 : Law A) ∈ output c A := by
  let f : (Fin (d+2) → ZMod 1) → A := fun _ => 0
  have h : Multi f := fun _ _ _ _ => (zero_add _).symm
  have he : law (applySymbol c f) = 1 := by
    funext χ; simp [law,mean,applySymbol,f]
  rw [←he]
  exact subset_closure (generated_mem c h)

lemma uniform_limit (hc : Primitive c) : (independent : Law A) ∈ output c A := by
  generalize hn : Nat.card A = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hA : Nontrivial A
    · have hn' : Nat.card (⊤ : AddSubgroup A) ≠ 1 := by
        simpa using (Finite.one_lt_card (α:=A)).ne'
      obtain ⟨K,_,hp⟩ := prime_inside ⊤ hn'
      let π := QuotientAddGroup.mk' K
      have hπ := QuotientAddGroup.mk'_surjective K
      have hp' : (Nat.card π.ker).Prime := by
        rw [show π.ker = K from QuotientAddGroup.ker_mk' K];exact hp
      letI := Fintype.ofFinite (A ⧸ K)
      have hq : Nat.card (A ⧸ K) < n := by
        rw [←hn,←K.card_mul_index,K.index_eq_card]
        exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
      have hh := ih _ hq (A:=A ⧸ K) rfl
      have hi : forward π independent = independent := law_surjection π hπ
      rw [←hi] at hh
      have hl := stage_subset _ _ (translate hc hπ hp' hh)
      rw [liftLaw_stable hπ (by rw [full_stabilizer];exact le_top)] at hl
      exact hl
    · haveI : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
      have he : (independent : Law A) = 1 := by
        funext χ
        have hh : χ = 0 := by
          ext x; rw [Subsingleton.elim x 0]; simp
        simp [hh,independent_apply]
      rw [he]
      exact output_one c

theorem final_law (hc : Primitive c) :
    stage (output c A) (ω^(d:Rank)*(primeLength (Nat.card A) : Rank)) = {independent} := by
  apply Subset.antisymm
  · rw [← PrimitiveInverse.last_law (κ:=Fin (d+2)) (Fintype.card_fin _)]
    exact stage_mono (output_sub _) _
  · apply singleton_subset_iff.mpr
    exact lower hc (uniform_limit hc) (by rw [full_stabilizer];simp)

end WordSpectrum
