import ValuedHulls.Minor

/-! If every mixed determinant is bounded at the original scale,
at least one colour admits no improving substitution in any row. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B K Γ : Type*} [Fintype B] [DecidableEq B] [Field K]
  [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}

variable {n : ℕ} {p : K[X]} [Nonempty B]

lemma stable (R : Matrix B B K[X]) (hp : 0 < height ν n p)
    (hl : ∀ j < n, p.coeff j = 0)
    (hc : ∀ S, Cap ν (n * Fintype.card B)
      (height ν n p ^ Fintype.card B) (minor p R S).det) :
    ∃ j, ∀ i, Cap ν n (height ν n p) (R i j) := by
  by_contra! h
  let a := height ν n p
  have hx (j : B) := breaks (fun i => R i j) hp (not_forall.mpr (h j))
  choose m b hm hb hg hu edge using hx
  let D := Matrix.of fun i j => (R i j).coeff (m j)
  obtain ⟨S,hs,π,hπ,hσ⟩ := cycle (fun j i => ν (D i j) = b j) edge
  let A := minor (p.coeff n) D S
  let m' := fun j => if j ∈ S then m j else n
  let b' := fun j => if j ∈ S then b j else a
  have hv (j : B) : ν (A (π j) j) = b' j := by
    by_cases hj : j ∈ S
    · simpa [A,b',hj] using (hσ j hj).1.2
    simp [A,b',a,height,hj,hπ _ hj]
  have hpos (j : B) : 0 < b' j := by
    by_cases hj : j ∈ S
    · simpa [b',hj] using hb j
    simpa [b',hj,a] using hp
  apply no_gain _ A m' b' hp (hc S) _ hpos
  · intro j i
    by_cases hj : j ∈ S
    · simpa [A,m',D,hj] using
        (show Begins (R i j) (m j) ((R i j).coeff (m j)) from ⟨(hu j i).1,rfl⟩)
    by_cases hi : i = j
    · subst i
      simpa [A,m',hj] using (show Begins p n (p.coeff n) from ⟨hl,rfl⟩)
    simp [A,m',hj,hi,Begins]
  · have hdiag (j) (hj : j ∉ S) (i) (hi : i ≠ j) : A i j = 0 := by
      simp [A,hj,hi]
    have hstrict (j) (hj : j ∈ S) (i) (hi : i ∈ S) (he : i ≠ π j) :
        ν (A i j) < ν (A (π j) j) := by
      rw [hv]
      simp only [A,minor_val,b',if_pos hj]
      exact lt_of_le_of_ne (hu j i).2 (fun hh => he ((hσ j hj).2 _ hi hh).symm)
    have hh (j) : 0 < ν (A (π j) j) := (hv j).symm ▸ hpos j
    exact (dominant _ S π hπ hh hdiag hstrict).trans (prod_congr rfl (fun j _ => hv j))
  · intro hall
    have hu' (i : B) (hi : i ∈ S) : a < b' i := by
      have ht : m i = n := by simpa [m',hi] using hall i
      simpa [b',hi,a] using hg i ht
    obtain ⟨j,hj⟩ := hs
    refine ⟨fun i => ?_,j,hu' j hj⟩
    by_cases hi : i ∈ S
    · exact (hu' i hi).le
    exact le_of_eq (by simp [b',hi,a])
  intro i
  by_cases hi : i ∈ S <;> simp [m',hi,hm]

#print axioms stable

end ValuedHulls
