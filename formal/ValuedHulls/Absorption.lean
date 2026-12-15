import ValuedHulls.Stable
import ValuedHulls.Specialize

/-! A maximum rainbow matrix absorbs all the alternatives in a single colour. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B K Γ : Type*} [Fintype B] [DecidableEq B] [Field K]
  [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}

variable [Nonempty B] {n : ℕ}

def patch (M N : Matrix B B K[X]) (S : Finset B) :=
  Matrix.of fun i j => if j ∈ S then N i j else M i j

omit [Nonempty B] in
lemma adj_patch (M N : Matrix B B K[X]) (S : Finset B) :
    M.adjugate * patch M N S = minor M.det (M.adjugate * N) S := by
  ext i j
  by_cases hj : j ∈ S
  · simp [Matrix.mul_apply,patch,hj]
  have h : (M.adjugate * patch M N S) i j = (M.adjugate * M) i j := by
    simp [Matrix.mul_apply,patch,hj]
  rw [h,Matrix.adjugate_mul]
  by_cases he : i = j <;> simp [hj,he]

lemma one_column (M N : Matrix B B K[X]) (hp : 0 < height ν n M.det)
    (hl : ∀ j < n, M.det.coeff j = 0)
    (hc : ∀ S, Cap ν n (height ν n M.det) (patch M N S).det) :
    ∃ j, ∃ t : B → K, (∀ i, ν (t i) ≤ 1) ∧
      ∀ i, ∑ k, (M i k).coeff 0 * t k = (N i j).coeff 0 := by
  have h' (S) : Cap ν (n * Fintype.card B)
      (height ν n M.det ^ Fintype.card B) (minor M.det (M.adjugate * N) S).det := by
    rw [← adj_patch,Matrix.det_mul,Matrix.det_adjugate]
    have hb : Fintype.card B - 1 + 1 = Fintype.card B := Nat.sub_add_cancel Fintype.card_pos
    have he := (show Cap ν n (height ν n M.det) M.det from ⟨hl,le_rfl⟩).times
      (hc S) (Fintype.card B-1)
    rwa [hb] at he
  obtain ⟨j,hj⟩ := stable _ hp hl h'
  have hv (i) : Cap ν n (height ν n M.det) (M.cramer (fun l => N l j) i) := by
    rw [Matrix.cramer_eq_adjugate_mulVec]
    exact hj i
  exact ⟨j,specialize M _ hp hl (fun i => (hv _).1) (fun i => (hv _).2)⟩

lemma absorbs {E : Type*} (S : B → Finset E) (A : B → E → B → K[X])
    (f : B → E) (hf : ∀ j, f j ∈ S j)
    (hp : 0 < height ν n (volume fun j => A j (f j)))
    (hl : ∀ k < n, (volume fun j => A j (f j)).coeff k = 0)
    (hc : ∀ g : B → E, (∀ j, g j ∈ S j) →
      Cap ν n (height ν n (volume fun j => A j (f j))) (volume fun j => A j (g j))) :
    ∃ j, ∀ y ∈ S j, ∃ t : B → K, (∀ i, ν (t i) ≤ 1) ∧
      ∀ i, ∑ k, (A k (f k) i).coeff 0 * t k = (A j y i).coeff 0 := by
  by_contra h
  push Not at h
  choose g hg he using h
  let M := array fun j => A j (f j)
  let N := array fun j => A j (g j)
  have ht (T : Finset B) : Cap ν n (height ν n M.det) (patch M N T).det := by
    let s := fun j => if j ∈ T then g j else f j
    have hs (j) : s j ∈ S j := by unfold s; split; exact hg j; exact hf j
    have hz : patch M N T = array (fun j => A j (s j)) := by
      ext i j
      by_cases h : j ∈ T <;> simp [patch,s,M,N,h]
    rw [hz]
    exact hc _ hs
  obtain ⟨j,t,ht',ht''⟩ := one_column M N hp hl ht
  obtain ⟨i,hi⟩ := he j t ht'
  exact hi (ht'' i)

end ValuedHulls
