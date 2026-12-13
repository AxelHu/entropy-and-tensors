import SecretForcing.Rank

/-!
# A one-secret layer

If a twist A and an ordinary share Y both cost at most one above
the parent Z, then every old private reconstruction X of Y still
reconstructs Y. The lemma also measures the loss under slack caps.
-/
namespace SecretForcing.Rank
variable {α : Type*} (r : Rank α) {A Y Z X D : Set α}

lemma determine_via {u : ℝ} (p : r.c D (A ∪ Z) = 1) (q : r.c D (Y ∪ A) = 0)
    (q' : r.c D (X ∪ A) = 0) (e : r.c Y Z ≤ 1 + u) :
    r.c Y (A ∪ (Z ∪ X)) ≤ u := by
  have e1 : r.c D (Y ∪ (A ∪ Z)) = 0 := r.recover D (by tauto_set) q
  have e2 : r.c D (A ∪ (Z ∪ X)) = 0 := r.recover D (by tauto_set) q'
  have ey : r.c Y (A ∪ Z) ≤ 1 + u := (r.anti Y Set.subset_union_right).trans e
  have h1 := r.swap D Y (A ∪ Z)
  have h2 := r.add_cost D Y (A ∪ (Z ∪ X))
  have h3 := r.anti Y (show D ∪ (A ∪ Z) ⊆ D ∪ (A ∪ (Z ∪ X)) by tauto_set)
  linarith only [h1,h2,h3,p,e1,e2,ey]

theorem step {u v w : ℝ} (p : r.c D (A ∪ Z) = 1) (q : r.c D (Y ∪ A) = 0)
    (q' : r.c D (X ∪ A) = 0) (p' : r.c D (Y ∪ (Z ∪ X)) = 1)
    (ey : r.c Y Z ≤ 1 + u) (ea : r.c A Z ≤ 1 + v) (ez : r.c Z X ≤ w) :
    r.c Y X ≤ u + v + w := by
  have e1 := r.determine_via p q q' ey
  have e2 := r.unit p' (r.recover D (show X ∪ A ⊆ A ∪ (Y ∪ (Z ∪ X)) by tauto_set) q')
  have e3 := r.anti A (show Z ⊆ Z ∪ X by tauto_set)
  have h := r.swap A Y (Z ∪ X)
  linarith only [e1,e2,e3,h,ea,ez,r.add_cost Z Y X]

lemma cap {k δ e : ℝ} (hy : r.h Y ≤ k + 1 + δ) (hz : k ≤ r.h Z)
    (he : r.c Z Y ≤ e) : r.c Y Z ≤ 1 + δ + e := by
  unfold c at *
  rw [Set.union_comm Y Z]
  linarith

lemma sharp {k : ℝ} (p : r.c D (A ∪ Z) = 1) (q : r.c D (Y ∪ A) = 0)
    (hy : r.h Y ≤ k + 1) (hz : r.h Z = k) (he : r.c Z Y = 0) :
    r.h Y = k + 1 := by
  have e1 := r.unit p (r.recover D (show Y ∪ A ⊆ Y ∪ (A ∪ Z) by tauto_set) q)
  have e2 := r.anti Y (show Z ⊆ A ∪ Z by tauto_set)
  unfold c at *
  rw [Set.union_comm Z Y] at he
  linarith

end SecretForcing.Rank
