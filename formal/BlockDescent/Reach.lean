import BlockDescent.Operator
import BlockDescent.Column

/-! Weighted Hall expansion and the image of a random row. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {p q n k : ℕ} {F : Probe H A C} {S T : Submodule ℤ A}

def reach (F : Probe H A C) (S : Submodule ℤ A) : Submodule ℤ C :=
  ⨆ h, S.map (F h)

lemma reach_mem (F : Probe H A C) (h : H) {x : A} (hx : x ∈ S) :
    F h x ∈ reach F S :=
  le_iSup (fun h => S.map (F h)) h (show F h x ∈ S.map (F h) from ⟨x,hx,rfl⟩)

lemma reach_le {M : Submodule ℤ C} (h : ∀ t x, x ∈ S → F t x ∈ M) :
    reach F S ≤ M := by
  apply iSup_le
  rintro t _ ⟨x,hx,rfl⟩
  exact h t x hx

lemma reach_mono (F : Probe H A C) (h : S ≤ T) : reach F S ≤ reach F T :=
  reach_le fun a _ hx => reach_mem F a (h hx)

def Hall (F : Probe H A C) (p q : ℕ) :=
  ∀ S : Submodule ℤ A, Nat.card S ^ p ≤ Nat.card (reach F S) ^ q

def Strict (F : Probe H A C) (p q : ℕ) :=
  ∀ S : Submodule ℤ A, S ≠ ⊥ → S ≠ ⊤ →
    Nat.card S ^ p < Nat.card (reach F S) ^ q

def readRow {I : Type*} [Fintype I] (F : Probe H A C) (x : I → A) :
    (I → H) →ₗ[ℤ] C where
  toFun w := ∑ i, F (w i) (x i)
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum]

lemma read_apply {I : Type*} [Fintype I] (x : I → A) (w : I → H) :
    readRow F x w = ∑ i, F (w i) (x i) := rfl

lemma read_range {I : Type*} [Fintype I] (F : Probe H A C) (x : I → A) :
    (readRow F x).range = reach F (span ℤ (Set.range x)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    rw [read_apply]
    exact Submodule.sum_mem _ fun i _ => reach_mem F _ (Submodule.subset_span
      (Set.mem_range_self i))
  · apply reach_le
    intro t
    suffices span ℤ (Set.range x) ≤ (readRow F x).range.comap (F t) from
      fun _ hx => this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨fun j => if j=i then t else 0,?_⟩
    rw [read_apply,sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp

end
end BlockDescent
