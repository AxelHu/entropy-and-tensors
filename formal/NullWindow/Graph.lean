import NullWindow.Rectangle

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {E F : Submodule K W} {A S : Submodule K V} {P Q : V →ₗ[K] W}

def graphDiff (A : Submodule K V) (P Q : V →ₗ[K] W) (k : ℕ) :=
  (strip A k).mkQ.comp (pull P k - pull Q k)

lemma in_graphDiff {f : Alt K W k} :
    f ∈ (graphDiff A P Q k).ker ↔ pull P k f - pull Q k f ∈ strip A k :=
  (Submodule.Quotient.mk_eq_zero (strip A k))

lemma graph_cond (ha : A ≤ S) (hpq : ∀ x ∈ S, P x = Q x)
    (hon : ∀ y, ∃ x ∈ S, P x = y) (hE : E ≤ A.map P)
    (hF : F ≤ (P - Q).range) (hEF : Disjoint E F) (k : ℕ) :
    (graphDiff A P Q (k+2)).ker ≤ strip E _ ⊔ strip F _ := by
  intro f hf
  apply split_mixed hEF
  intro x hx y hy
  obtain ⟨a,ha',rfl⟩ := hE hx
  obtain ⟨b,rfl⟩ := hF hy
  have hn := LinearMap.mem_ker.mp (in_strip.mp (in_graphDiff.mp hf) ha')
  ext v
  choose w hw hPw using fun i => hon (v i)
  let u := Matrix.vecCons a (Matrix.vecCons b w)
  have he : (pull P _ f - pull Q _ f) u = 0 := by
    unfold u
    rw [←AlternatingMap.curryLeft_apply_apply,hn]
    rfl
  have hP : P ∘ u = Matrix.vecCons (P a) (Matrix.vecCons (P b) v) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact hPw j
  have hQ : Q ∘ u = Matrix.vecCons (P a) (Matrix.vecCons (Q b) v) := by
    funext j
    cases j using Fin.cases with
    | zero => exact (hpq a (ha ha')).symm
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (hpq _ (hw j)).symm.trans (hPw j)
  change f (P ∘ u) - f (Q ∘ u) = 0 at he
  rw [hP,hQ] at he
  rw [LinearMap.sub_apply,map_sub]
  exact he

variable [FiniteDimensional K W]

/-- A pair of lifts differing in the fibre gives a second-order reserve
after charging the centre, outside the naive first-order kernel. -/
theorem graph_gain (ha : A ≤ S) (hpq : ∀ x ∈ S, P x = Q x)
    (hon : ∀ y, ∃ x ∈ S, P x = y) (hE : E ≤ A.map P)
    (hF : F ≤ (P - Q).range) (hEF : Disjoint E F) (k : ℕ) :
    finrank K E * finrank K F * (cod (E ⊔ F)).choose k ≤
    finrank K (graphDiff A P Q (k+2)).range := by
  have hs := Submodule.finrank_mono (graph_cond ha hpq hon hE hF hEF k)
  have he := LinearMap.finrank_range_add_finrank_ker (graphDiff A P Q (k+2))
  have hr := rectangle_loss hEF k
  omega

end NullWindow
end
