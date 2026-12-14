import SecretForcing.Step
import Mathlib.Data.Finset.Card

/-!
# A general transfer principle

Each node has an ordinary share and a twist. Each non-root pair
reconstructs the secret and already determines its ordinary parent
on either side. This forces *every* original ordinary share from any
private coalition that determined it, with quantitative stability.
-/

namespace SecretForcing
variable {α ι : Type*} {r s : Rank α}
namespace Rank

lemma across {A B C : Set α} (h : r.c B C = 0) :
    r.c A (B ∪ C) = r.c A C := by
  exact le_antisymm (r.anti _ Set.subset_union_right)
    (by simpa [h] using r.add_cost B A C)

lemma trans {A B C : Set α} (h : r.c A B = 0) (h' : r.c B C = 0) :
    r.c A C = 0 :=
  le_antisymm (by simpa [h,h'] using r.triangle B A C) (r.nn _ _)

lemma soft_cap {Y Z : Set α} {k δ e : ℝ}
    (hy : r.h Y ≤ k + 1 + δ) (hz : k - e ≤ r.h Z) (he : r.c Z Y ≤ e) :
    r.c Y Z ≤ 1 + (2*e + δ) := by
  unfold c at *
  rw [Set.union_comm Y Z]
  linarith

end Rank

structure Tower (r : Rank α) (ι : Type*) where
  D : Set α
  Y : ι → Set α
  A : ι → Set α
  k : ι → ℕ
  privateY : ∀ i, r.c D (Y i) = 1
  privateA : ∀ i, r.c D (A i) = 1
  layer : ∀ i, k i ≠ 0 →
    r.c D (Y i ∪ A i) = 0 ∧
    ∃ j, k i = k j + 1 ∧ r.c (Y j) (Y i) = 0 ∧ r.c (Y j) (A i) = 0

namespace Tower
variable {T : Tower r ι} {δ : ℝ}

structure Alternative (T : Tower r ι) (s : Rank α) (δ : ℝ) : Prop where
  nn : 0 ≤ δ
  access : ∀ S, s.c T.D S = r.c T.D S
  capY : ∀ i, s.h (T.Y i) ≤ T.k i + δ
  capA : ∀ i, s.h (T.A i) ≤ T.k i + δ

def error : ℕ → ℝ → ℝ
  | 0, δ => δ
  | n+1, δ => 5 * error n δ + 2 * δ

lemma error_nn (h : 0 ≤ δ) (n : ℕ) : 0 ≤ error n δ := by
  induction n with
  | zero => exact h
  | succ n ih => rw [error]; linarith

def Forced (T : Tower r ι) (s : Rank α) (δ : ℝ) (i : ι) : Prop :=
  T.k i - error (T.k i) δ ≤ s.h (T.Y i) ∧
    ∀ X, r.c T.D X = 1 → r.c (T.Y i) X = 0 →
      s.c (T.Y i) X ≤ error (T.k i) δ

theorem force (a : T.Alternative s δ) (i : ι) : T.Forced s δ i := by
  by_cases hi : T.k i = 0
  · have hc := a.capY i
    rw [hi,Nat.cast_zero,zero_add] at hc
    unfold Forced
    rw [hi,error,Nat.cast_zero]
    exact ⟨(sub_le_self _ a.nn).trans (s.empty.symm.le.trans (s.mono (Set.empty_subset _))),
      fun X _ _ => (s.bound _ _).trans hc⟩
  obtain ⟨hq,j,hk,hy,ha⟩ := T.layer i hi
  have ih := force a j
  let e := error (T.k j) δ
  have he : 0 ≤ e := error_nn a.nn _
  have cy := ih.2 _ (T.privateY i) hy
  have ca := ih.2 _ (T.privateA i) ha
  have ey := Rank.soft_cap (Y := T.Y i) (δ := δ) (by
    simpa only [hk,Nat.cast_add,Nat.cast_one] using a.capY i) ih.1 cy
  have ea := Rank.soft_cap (Y := T.A i) (δ := δ) (by
    simpa only [hk,Nat.cast_add,Nat.cast_one] using a.capA i) ih.1 ca
  have p : s.c T.D (T.A i ∪ T.Y j) = 1 := by
    rw [a.access,Set.union_comm,Rank.across ha,T.privateA]
  have q : s.c T.D (T.Y i ∪ T.A i) = 0 := (a.access _).trans hq
  unfold Forced
  rw [hk,error,Nat.cast_add,Nat.cast_one]
  constructor
  · have u := s.unit p (s.recover T.D
      (show T.Y i ∪ T.A i ⊆ T.Y i ∪ (T.A i ∪ T.Y j) by tauto_set) q)
    have b : 1 ≤ s.c (T.Y i) (T.Y j) := u.trans (s.anti _ Set.subset_union_right)
    have c := ih.1
    unfold Rank.c at b cy
    rw [Set.union_comm] at cy
    unfold e at he
    linarith only [b,c,cy,he,a.nn]
  · intro X hp hx
    have hz := Rank.trans hy hx
    have ez := ih.2 _ hp hz
    have p' : s.c T.D (T.Y i ∪ (T.Y j ∪ X)) = 1 := by
      rw [a.access,Rank.across (r.recover _ Set.subset_union_right hx),Rank.across hz,hp]
    have q' : s.c T.D (X ∪ T.A i) = 0 := by
      have h := r.recover T.D (show T.Y i ∪ T.A i ⊆ T.Y i ∪ (X ∪ T.A i) by tauto_set) hq
      rw [Rank.across (r.recover _ Set.subset_union_left hx)] at h
      exact (a.access _).trans h
    linarith only [s.step p q q' p' ey ea ez]
termination_by T.k i
decreasing_by omega

end Tower
end SecretForcing
