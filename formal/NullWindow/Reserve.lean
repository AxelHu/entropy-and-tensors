import NullWindow.Graph
import FactorialThreshold.Joint

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {E F : Submodule K W} {A S : Submodule K V}
  {P Q : V →ₗ[K] W} {s : Finset (Submodule K V)}

lemma lift_strip (hP : P.ker ∈ s) (hon : ∀ y, ∃ x ∈ S, P x = y)
    (f : Alt K W (h+1)) : pull P (h+1) f ∈ bands s (h+1) := by
  have hps : Surjective P := fun y => by obtain ⟨x,_,hx⟩ := hon y; exact ⟨x,hx⟩
  have hp : strip P.ker (h+1) ≤ bands s (h+1) :=
    le_iSup_of_le P.ker (le_iSup_of_le hP le_rfl)
  exact hp (in_strip.mpr ((pull_range _ hps _).mp ⟨f,rfl⟩))

lemma graph_reserve (A : Submodule K V) (hP : P.ker ∈ s) (hQ : Q.ker ∈ s)
    (hpq : ∀ x ∈ S, P x = Q x) (hon : ∀ y, ∃ x ∈ S, P x = y) (h : ℕ) :
    (graphDiff A P Q (h+1)).range ≤
      (bands s (h+1) ⊓ (pull S.subtype (h+1)).ker).map (strip A (h+1)).mkQ := by
  rintro _ ⟨f,rfl⟩
  refine ⟨pull P _ f - pull Q _ f,⟨?_,?_⟩,rfl⟩
  · have hq : ∀ y, ∃ x ∈ S, Q x = y := fun y => by
      obtain ⟨x,hx,e⟩ := hon y
      exact ⟨x,hx,(hpq x hx).symm.trans e⟩
    exact Submodule.sub_mem _ (lift_strip hP hon f) (lift_strip hQ hq f)
  have hcomp : P.comp S.subtype = Q.comp S.subtype := by
    ext x
    exact hpq x x.property
  apply LinearMap.mem_ker.mpr
  rw [map_sub,sub_eq_zero]
  change pull (P.comp S.subtype) _ f = pull (Q.comp S.subtype) _ f
  rw [hcomp]

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- A finite dense-fibre rank inequality including the independent mixed reserve. -/
theorem graph_price (ha : ∀ U ∈ s, U ⊔ S = ⊤) (hr : cod A = r)
    (hAS : A ≤ S) (hP : P.ker ∈ s) (hQ : Q.ker ∈ s)
    (hpq : ∀ x ∈ S, P x = Q x) (hon : ∀ y, ∃ x ∈ S, P x = y)
    (hE : E ≤ A.map P) (hF : F ≤ (P - Q).range) (hEF : Disjoint E F) (h : ℕ) :
    volume (reduced S s) (h+2) + r.choose (h+2) +
        finrank K E * finrank K F * (cod (E ⊔ F)).choose h ≤
    volume (insert A s) (h+2) + (meetRank S A s).choose (h+2) := by
  let p := pull S.subtype (h+2)
  let X := strip A (h+2)
  let Y := bands s (h+2)
  have hy : Y.map p = bands (reduced S s) (h+2) := reduced_bands ha (h+1)
  have hz : (X ⊓ Y).map p ≤ strip (cut S A ⊔ common (reduced S s)) (h+2) := by
    rw [←strip_cap]
    apply le_inf
    · exact (Submodule.map_mono inf_le_left).trans (band_map S A (h+1))
    · exact (Submodule.map_mono inf_le_right).trans (hy.le.trans (bands_le _ (h+1)))
  have h1 := Submodule.finrank_mono hz
  rw [rank_strip] at h1
  have h2 := image_cost p (X ⊓ Y)
  have h3 := image_cost p Y
  rw [hy] at h3
  have h4 := image_cost X.mkQ (Y ⊓ p.ker)
  rw [Submodule.ker_mkQ,inf_comm _ X,←inf_assoc] at h4
  have h5 := X.finrank_sup_add_finrank_inf_eq Y
  have h6 : finrank K X = r.choose (h+2) := (rank_strip A).trans (by rw [hr])
  have h7 : bands (insert A s) (h+2) = X ⊔ Y := Finset.iSup_insert A s _
  have h8 : finrank K E * finrank K F * (cod (E ⊔ F)).choose h ≤
      finrank K ((Y ⊓ p.ker).map X.mkQ) :=
    (graph_gain hAS hpq hon hE hF hEF h).trans
      (Submodule.finrank_mono (graph_reserve A hP hQ hpq hon (h+1)))
  unfold volume meetRank
  rw [h7]
  omega


end NullWindow
end
