import PolynomialSpectrum.Blocks
import PolynomialSpectrum.Upper
import BiasSpectrum.Moments
import PrimitiveInverse.Inverse

/-! Multilinear witnesses attain the last block, also after taking the zero mass. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {κ A : Type} [Fintype κ] [DecidableEq κ]
  [AddCommGroup A] [Fintype A] {d : ℕ}

omit [Fintype A] in
lemma include_laws : laws κ A ⊆ cloud (Fintype.card κ) A := by
  apply closure_mono
  rintro _ ⟨X,P,hp,rfl⟩
  exact ⟨{obj:=∀ i, (X i).obj},P,multilinear hp,rfl⟩

omit [Fintype A] in
lemma cloud_normalized {μ : Law A} (hμ : μ ∈ cloud d A) : μ 0 = 1 := by
  have he : exactLaws d A ⊆ {ν : Law A | ν 0 = 1} := by
    rintro _ ⟨X,P,_,rfl⟩
    exact law_zero P
  exact closure_minimal he (isClosed_eq (continuous_apply _) continuous_const) hμ

theorem cloud_last (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    stage (cloud (d+2) A) (ω^(d:Rank)*(primeLength (Nat.card A):Rank)) =
      {independent} := by
  refine Subset.antisymm ?_ ?_
  · intro μ hμ
    have h := stabilizer_upper hμ
    have ht : stabilizer μ = ⊤ := by
      apply AddSubgroup.eq_of_le_of_card_ge le_top
      apply le_of_not_gt
      intro hh
      have hk := length_strict (AddSubgroup.card_dvd_of_le le_top) hh
      rw [show Nat.card (⊤ : AddSubgroup A) = Nat.card A by simp] at hk
      exact h.not_gt hk
    change μ = independent
    funext χ
    rw [independent_apply]
    split
    next he =>
      rw [he]
      exact cloud_normalized (stage_subset _ _ hμ)
    next he =>
      by_contra hn
      apply he
      ext a
      exact (show a ∈ stabilizer μ by rw [ht];exact AddSubgroup.mem_top _) χ hn
  · have h := include_laws (κ:=Fin (d+2)) (A:=A)
    rw [Fintype.card_fin] at h
    rw [←laws_last (PrimitiveInverse.inverse (Fin (d+2))) (Fintype.card_fin _)]
    exact stage_mono h _

def zeroCoord (μ : Law A) := (atom 0 μ).re

lemma zeroCoord_law {X : Type} [Fintype X] (f : X → A) : zeroCoord (law f) = mass f := by
  rw [zeroCoord,atom_law]
  simp [mass,Fintype.expect_eq_sum_div_card]

lemma lower_coord (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    closure (moment 1 '' genuine (Fin (d+2)) A) ⊆ zeroCoord '' cloud (d+2) A := by
  have hc : Continuous (zeroCoord (A:=A)) := Complex.continuous_re.comp (atom_cont _)
  refine closure_minimal ?_ ((cloud_compact _ _).image hc).isClosed
  rintro _ ⟨_,⟨X,P,hp,rfl⟩,rfl⟩
  have he := multilinear hp
  rw [Fintype.card_fin] at he
  refine ⟨law P,mem_cloud he,?_⟩
  rw [zeroCoord,atom_law,←moment_one hp,Complex.ofReal_re]

theorem fixed_mass_last (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    stage (zeroCoord '' cloud (d+2) A) (ω^(d:Rank)*(primeLength (Nat.card A):Rank)) =
      {(Fintype.card A:ℝ)⁻¹} := by
  have hc : Continuous (zeroCoord (A:=A)) := Complex.continuous_re.comp (atom_cont _)
  refine Subset.antisymm ((compact_stage_image (cloud_compact _ _) hc _).trans ?_) ?_
  · rw [cloud_last,image_singleton]
    apply singleton_subset_iff.mpr
    change zeroCoord (law (id : A → A)) = _
    rw [zeroCoord_law]
    rw [mass,Fintype.expect_eq_sum_div_card,Finset.sum_eq_single (0 : A)]
    · simp [one_div]
    · intro a _ ha;simp [ha]
    · simp
  · have h := moment_last (κ:=Fin (d+2)) (A:=A)
      (PrimitiveInverse.inverse _) (Fintype.card_fin _) (show 0 < 1 by decide)
    rw [←h]
    exact stage_mono (lower_coord d A) _

#print axioms cloud_last
#print axioms fixed_mass_last

end PolynomialSpectrum
