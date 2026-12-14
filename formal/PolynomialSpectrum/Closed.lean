import PolynomialSpectrum.AllInputs
import PolynomialSpectrum.Cloud

/-! Actual bounded-degree polynomial laws are closed, also with a linear block. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


def mixed (d : ℕ) (A : Type) [AddCommGroup A] : Set (Law A) :=
  {μ | ∃ (X Y : Alphabet) (F : X.obj × Y.obj → A), Split d F ∧
    (∀ x, F (x,0) = 0) ∧ law F = μ}

variable {A : Type} [AddCommGroup A] [Fintype A] {d : ℕ}

theorem mixed_closed (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    IsClosed (mixed d A) := by
  apply isClosed_of_closure_subset
  intro μ h
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose X Y F hf hz he using hs
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨S,T,R,hr,he',hχ⟩ := all_inputs (P:=F)
    (X:=fun n => (X n).obj) (Y:=fun n => (Y n).obj) hf u
  refine ⟨S,T,R,hr,he' (Eventually.of_forall hz),?_⟩
  have ha : Tendsto (fun n => law (F n)) u (𝓝 μ) :=
    (ht.mono_left (Ultrafilter.of_le _)).congr' (Eventually.of_forall fun n => (he n).symm)
  exact tendsto_nhds_unique (tendsto_pi_nhds.mpr hχ) ha

omit [Fintype A] in
lemma mixed_subset : mixed d A ⊆ cloud d A := by
  rintro _ ⟨_,_,F,hf,_,rfl⟩
  exact mem_cloud hf.poly

lemma mixed_compact (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    IsCompact (mixed d A) :=
  (cloud_compact d A).of_isClosed_subset (mixed_closed _ _) mixed_subset

theorem attained (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    cloud d A = exactLaws d A := by
  refine Subset.antisymm ?_ subset_closure
  intro μ h
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose X P hp he using hs
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let F (n : ℕ) (p : (X n).obj × ZMod 1) := P n p.1
  have hf (n : ℕ) : Split d (F n) := Split.constant_y (hp n)
  obtain ⟨S,T,R,hr,_,hχ⟩ := all_inputs (P:=F)
    (X:=fun n => (X n).obj) (Y:=fun _ => ZMod 1) hf u
  refine ⟨{obj:=S.obj × T.obj},R,hr.poly,?_⟩
  have ha : Tendsto (fun n => law (F n)) u (𝓝 μ) := by
    apply (ht.mono_left (Ultrafilter.of_le _)).congr'
    refine Eventually.of_forall fun n => ?_
    rw [←he n]
    exact (law_pullback (AddMonoidHom.fst (X n).obj (ZMod 1))
      (fun x => ⟨(x,0),rfl⟩) (P n)).symm
  exact tendsto_nhds_unique (tendsto_pi_nhds.mpr hχ) ha

theorem exact_compact (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    IsCompact (exactLaws d A) := attained d A ▸ cloud_compact d A

#print axioms attained
#print axioms mixed_closed

end PolynomialSpectrum
