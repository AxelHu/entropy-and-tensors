import SecretForcing.Tower
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Recovering neutral joint entropies without auxiliary meet nodes

Conditionally on any fixed neutral coalition, each difference between
a share and its parent is read off from one access test. The test uses
the twist and the parent, not any external information about the group.
-/
namespace SecretForcing
variable {α ι : Type*} {r s : Rank α}

lemma Rank.digit {Y A Z X D : Set α} {u v : ℝ}
    (p : s.c D (A ∪ Z) = 1) (q : s.c D (Y ∪ A) = 0)
    (p' : s.c D (Y ∪ (Z ∪ X)) = 1)
    (ey : s.c Y Z ≤ 1 + u) (ea : s.c A Z ≤ 1 + v) :
    s.c D (A ∪ (Z ∪ X)) ≤ s.c Y (Z ∪ X) ∧
    s.c Y (Z ∪ X) ≤ s.c D (A ∪ (Z ∪ X)) + u + v := by
  have hr := s.recover D (show Y ∪ A ⊆ Y ∪ (A ∪ (Z ∪ X)) by tauto_set) q
  have hr' := s.recover D (show Y ∪ A ⊆ Y ∪ (A ∪ Z) by tauto_set) q
  have e : s.c Y (D ∪ (A ∪ Z)) ≤ u := by
    have b := s.anti Y (show Z ⊆ A ∪ Z by tauto_set)
    linarith only [ey,b,s.swap Y D (A ∪ Z),p,hr']
  have j := s.anti Y (show D ∪ (A ∪ Z) ⊆ D ∪ (A ∪ (Z ∪ X)) by tauto_set)
  have h := s.unit p' (s.recover D (show Y ∪ A ⊆ A ∪ (Y ∪ (Z ∪ X)) by tauto_set) q)
  have g := s.anti A (show Z ⊆ Z ∪ X by tauto_set)
  have t := s.anti Y (show Z ∪ X ⊆ A ∪ (Z ∪ X) by tauto_set)
  constructor
  · linarith only [hr,s.swap Y D (A ∪ (Z ∪ X)),s.nn Y (D ∪ (A ∪ (Z ∪ X))),t]
  · linarith only [s.add_cost D Y (A ∪ (Z ∪ X)),s.swap A Y (Z ∪ X),e,j,h,g,ea]

namespace Tower
variable {T : Tower r ι} {δ : ℝ}

lemma error_zero (n : ℕ) : error n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [error,ih]

private lemma digit_sum (a : T.Alternative s δ)
    {i j : ι} (q : r.c T.D (T.Y i ∪ T.A i) = 0)
    (hk : T.k i = T.k j + 1) (hy : r.c (T.Y j) (T.Y i) = 0)
    (ha : r.c (T.Y j) (T.A i) = 0)
    {X : Set α} (px : r.c T.D (T.Y i ∪ (T.Y j ∪ X)) = 1) :
    let b := r.c T.D (T.A i ∪ (T.Y j ∪ X))
    let e := error (T.k j) δ
    s.c (T.Y j) X + b - e ≤ s.c (T.Y i) X ∧
    s.c (T.Y i) X ≤ s.c (T.Y j) X + b + (4*e + 2*δ) := by
  have ih := force a j
  have cy := ih.2 _ (T.privateY i) hy
  have ca := ih.2 _ (T.privateA i) ha
  have ey := Rank.soft_cap (Y := T.Y i) (δ := δ) (by
    simpa only [hk,Nat.cast_add,Nat.cast_one] using a.capY i) ih.1 cy
  have ea := Rank.soft_cap (Y := T.A i) (δ := δ) (by
    simpa only [hk,Nat.cast_add,Nat.cast_one] using a.capA i) ih.1 ca
  have p : s.c T.D (T.A i ∪ T.Y j) = 1 := by
    rw [a.access,Set.union_comm,Rank.across ha,T.privateA]
  have h := Rank.digit p ((a.access _).trans q) ((a.access _).trans px) ey ea
  rw [a.access] at h
  have b := s.anti (T.Y j) (show T.Y i ⊆ T.Y i ∪ X by tauto_set)
  dsimp only
  constructor
  · linarith only [h.1,b,cy,s.swap (T.Y i) (T.Y j) X]
  · linarith only [h.2,s.add_cost (T.Y j) (T.Y i) X]

theorem transfer (a : T.Alternative s δ) (base : T.Alternative r 0) (X : Set α)
    (neutral : ∀ i j, r.c T.D (T.Y i ∪ (T.Y j ∪ X)) = 1) (i : ι) :
    |s.c (T.Y i) X - r.c (T.Y i) X| ≤ error (T.k i) δ := by
  by_cases hi : T.k i = 0
  · have hc := (s.bound _ X).trans (a.capY i)
    have he := (r.bound _ X).trans (base.capY i)
    rw [hi,Nat.cast_zero,zero_add] at hc he
    rw [hi,error,abs_le]
    constructor <;> linarith only [hc,he,s.nn (T.Y i) X,r.nn (T.Y i) X,a.nn]
  obtain ⟨hq,j,hk,hy,ha⟩ := T.layer i hi
  have ih := abs_le.mp (transfer a base X neutral j)
  have b := digit_sum base hq hk hy ha (neutral i j)
  have h := digit_sum a hq hk hy ha (neutral i j)
  dsimp only at b h
  rw [error_zero] at b
  rw [hk,error,abs_le]
  constructor <;> linarith only [ih.1,ih.2,b.1,b.2,h.1,h.2,a.nn,error_nn a.nn (T.k j)]
termination_by T.k i
decreasing_by omega


/-- Group any finite family of neutral shares. Duplicate indices are allowed. -/
theorem joint {β : Type*} (a : T.Alternative s δ) (base : T.Alternative r 0)
    (neutral : ∀ X ⊆ ⋃ i, T.Y i, r.c T.D X = 1) (f : β → ι) (J : Finset β) :
    |s.h (⋃ j ∈ J, T.Y (f j)) - r.h (⋃ j ∈ J, T.Y (f j))| ≤
      ∑ j ∈ J, error (T.k (f j)) δ := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [s.empty,r.empty]
  | @insert i J hi ih =>
    let X := ⋃ j ∈ J, T.Y (f j)
    have hx : X ⊆ ⋃ j, T.Y j :=
      Set.iUnion_subset fun j => Set.iUnion_subset fun _ => Set.subset_iUnion T.Y (f j)
    have p (j k) : r.c T.D (T.Y j ∪ (T.Y k ∪ X)) = 1 :=
      neutral _ (Set.union_subset (Set.subset_iUnion T.Y j)
        (Set.union_subset (Set.subset_iUnion T.Y k) hx))
    have ht := transfer a base X p (f i)
    have e : (⋃ j ∈ insert i J, T.Y (f j)) = T.Y (f i) ∪ X := by ext; simp [X]
    rw [e,Finset.sum_insert hi]
    have q : s.h (T.Y (f i) ∪ X) - r.h (T.Y (f i) ∪ X) =
        (s.c (T.Y (f i)) X - r.c (T.Y (f i)) X) + (s.h X - r.h X) := by
      unfold Rank.c; linarith
    rw [q]
    exact (abs_add_le _ _).trans (add_le_add ht ih)

theorem rigid {β : Type*} (a : T.Alternative s 0) (base : T.Alternative r 0)
    (neutral : ∀ X ⊆ ⋃ i, T.Y i, r.c T.D X = 1) (f : β → ι) (J : Finset β) :
    s.h (⋃ j ∈ J, T.Y (f j)) = r.h (⋃ j ∈ J, T.Y (f j)) := by
  have h := joint a base neutral f J
  simp only [error_zero,Finset.sum_const_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

end Tower
end SecretForcing
