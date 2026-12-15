import ValuedHulls.Unlabel

/-! Convexity for a valued field: all coefficients are in its valuation ring
and have sum one.  Use finite index sets, so points may even coincide. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E D B K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {ν : Valuation K Γ} {v : E → D → K}

def InHull (ν : Valuation K Γ) (v : E → D → K) (S : Finset E) (y : D → K) :=
  ∃ t : E → K, (∀ e, ν (t e) ≤ 1) ∧ ∑ e ∈ S, t e = 1 ∧
    ∀ i, ∑ e ∈ S, v e i * t e = y i

def Tverberg (ν : Valuation K Γ) (v : E → D → K) (r : ℕ) (P : Finset (Finset E)) :=
  #P = r ∧ ∅ ∉ P ∧ (∀ e, ∃! S ∈ P, e ∈ S) ∧
  ∃ y, ∀ S ∈ P, InHull ν v S y

lemma hull_singleton (ν : Valuation K Γ) (v : E → D → K) (e : E) :
    InHull ν v {e} (v e) := by
  exact ⟨fun _ => 1,by simp,by simp,by simp⟩

def lift (v : E → D → K) (e : E) : Option D → K
  | none => 1
  | some i => v e i

variable [Fintype D] [Fintype B] {σ : B × Option D → B}

lemma hull_of_center (u : Pos B (Option D) ≃ E) (c : B)
    (t : B × Option D → K) (ht : ∀ x, ν (t x) ≤ 1)
    (he : ∀ i, ∑ x ∈ slots σ c, lift v (u (some x)) i * t x = lift v (u none) i) :
    InHull ν v (cell u σ c) (v (u none)) := by
  let T : E → K := fun e => (u.symm e).elim 0 t
  have hu (x) : T (u (some x)) = t x := by simp [T]
  refine ⟨T,?_,?_,?_⟩
  · intro e
    obtain ⟨x,rfl⟩ := u.surjective e
    cases x <;> simp [T,ht]
  · simpa [cell,sum_map,hu,lift] using he none
  · intro i
    simpa [cell,sum_map,hu,lift] using he (some i)

lemma parts_good (u : Pos B (Option D) ≃ E) (hc : Balanced (Fintype.card D+1) σ)
    (hh : ∀ c, InHull ν v (cell u σ c) (v (u none))) :
    Tverberg ν v (Fintype.card B+1) (parts u σ) ∧
      {u none} ∈ parts u σ ∧ ∀ S ∈ parts u σ, InHull ν v S (v (u none)) := by
  have ha : ∀ S ∈ parts u σ, InHull ν v S (v (u none)) := by
    intro S h
    rcases mem_parts.mp h with rfl | ⟨c,rfl⟩
    · exact hull_singleton ν v _
    exact hh c
  refine ⟨⟨parts_card u (Nat.succ_pos _) hc,?_,parts_unique u σ,_,ha⟩,by simp,ha⟩
  intro h
  obtain ⟨_,_,he,_⟩ := ha ∅ h
  simp at he

end ValuedHulls
