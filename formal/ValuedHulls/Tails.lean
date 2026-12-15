import ValuedHulls.Deletion

/-! Distribution of the number of sampled points in a simplex; comparing two independent draws. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Pivot

variable {E D K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype D] (ν : Valuation K Γ) (v : E → D → K) (X : Finset E) (F : Finset (Finset E))

lemma small (hd : 0 < Fintype.card D) (hn : 2 ≤ #X)
    (hf : F ⊆ X.powersetCard (Fintype.card D + 1)) (a : ℕ) (ha : a ≤ #X) :
    #X * #(F.filter fun S => #(support ν (lift v) X S) ≤ a) ≤
      a * Fintype.card D * (#X).choose (Fintype.card D + 1) := by
  let d := Fintype.card D
  let A := F.filter fun S => #(support ν (lift v) X S) ≤ a
  let B := rich ν (lift v) X (a - d)
  have hab : Disjoint A B := by
    apply disjoint_left.mpr
    intro S hs ht
    have h := (mem_filter.mp hs).2
    have h' := ((rich_iff _ _ _ _ _).mp ht).2
    rw [Fintype.card_option] at h'
    unfold d at h'
    omega
  have hcard : #A + #B ≤ (#X).choose (d + 1) := by
    rw [← card_union_of_disjoint hab,← card_powersetCard]
    refine card_le_card (union_subset ((filter_subset _ _).trans hf) ?_)
    intro S hs
    have he := ((rich_iff _ _ _ _ _).mp hs).1
    rw [Fintype.card_option] at he
    exact mem_powersetCard.mpr he
  have h := affine ν v X (a - d) (by unfold d; omega)
  let n := #X - 1
  have he : #X = n + 1 := by unfold n; omega
  have hn' : 0 < n := by omega
  change #X * #A ≤ a * d * (#X).choose (d + 1)
  rw [he]
  rw [he] at ha hcard
  change #X * (n - (a - d)).choose d ≤ #B * (d + 1) at h
  rw [he] at h
  exact rescale n d #A a _ hd ha (affine_bound n d _ _ #B #A rfl h hcard) hn'

lemma pairs {I : Type*} (S : Finset I) (w : I → ℕ) :
    #S ^ 2 ≤ 2 * ∑ i ∈ S, #(S.filter (fun j => w j ≤ w i)) := by
  have h (i : I) (_ : i ∈ S) :
      #S ≤ #(S.filter (fun j => w j ≤ w i)) + #(S.filter (fun j => w i ≤ w j)) := by
    rw [← card_filter_add_card_filter_not (s:=S) (fun j => w j ≤ w i)]
    exact Nat.add_le_add_left (card_le_card fun j hj =>
      mem_filter.mpr ⟨(mem_filter.mp hj).1,(not_le.mp (mem_filter.mp hj).2).le⟩) _
  have hu := sum_le_sum h
  rw [sum_const,smul_eq_mul,sum_add_distrib,
    incidence S S (fun i j => w i ≤ w j)] at hu
  simpa only [pow_two,two_mul] using hu

end Pivot

end ValuedHulls
