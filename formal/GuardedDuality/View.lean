import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TautoSet
import Mathlib.Tactic.Ring

/-!
# Perfectness of a guarded observation

The randomness is finite and uniform in the application. We prove
perfect privacy by producing a permutation of all its states for
every pair of secret values. This also covers the case of arbitrarily
many twists with any one mandatory pad missing.
-/
namespace GuardedDuality

variable {Ω I J K : Type*} [Field K]

/-- Equality of two distinct global guards determines the secret. -/
theorem two_axes {a b d e s t : K} (ab : a ≠ b)
    (ha : s + a * d = t + a * e) (hb : s + b * d = t + b * e) : d = e := by
  have p : (a - b) * (d - e) = 0 := by linear_combination ha - hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr ab))

/-- A digit can be shifted while preserving the visible raw data and
every earlier digit. This does not require a consistent choice of
permutations across different levels or different contexts. -/
def Shift (obs : Ω → Ω → Prop) (z : Ω → ℕ → K) (j : ℕ) : Prop :=
  ∀ δ : K, ∃ π : Equiv.Perm Ω, ∀ x, obs x (π x) ∧
    (∀ i < j, z (π x) i = z x i) ∧ z (π x) j = z x j + δ

def Known (obs : Ω → Ω → Prop) (z : Ω → ℕ → K) (j : ℕ) : Prop :=
  ∀ x y, obs x y → z x j = z y j

/-- The information observed by one coalition after excluding two
global axes. All unguarded ingredients are collected in 'raw'. -/
structure View (Ω I J K : Type*) [Field K] where
  raw : Ω → Ω → Prop
  refl : ∀ x, raw x x
  z : Ω → ℕ → K
  slope : K
  left : Set I
  right : Set I
  need : Finset J
  shown : Set J
  plain : Set ℕ
  twist : Set ℕ
  down : ∀ j ∈ plain, ∀ i ≤ j, i ∈ plain
  prev : ∀ j ∈ twist, ∀ i < j, i ∈ plain
  decideDigit : Disjoint left right → ↑need ⊆ shown →
    ∀ j ∈ twist, Known raw z j ∨ Shift raw z j

abbrev Coins (Ω I J K : Type*) := Ω × K × (I → K) × (J → K)

namespace View
variable (v : View Ω I J K)

def reads : Prop :=
  ¬ Disjoint v.left v.right ∨
  (↑v.need ⊆ v.shown ∧ ∃ j ∈ v.twist, j ∈ v.plain ∨ Known v.raw v.z j)

structure SameView (v : View Ω I J K) (d : K) (x : Coins Ω I J K)
    (e : K) (y : Coins Ω I J K) : Prop where
  raw : v.raw x.1 y.1
  global : x.2.1 + v.slope * d = y.2.1 + v.slope * e
  left : ∀ i ∈ v.left, x.2.2.1 i = y.2.2.1 i
  right : ∀ i ∈ v.right, d + x.2.2.1 i = e + y.2.2.1 i
  mask : ∀ i ∈ v.shown, x.2.2.2 i = y.2.2.2 i
  plain : ∀ i ∈ v.plain, v.z x.1 i = v.z y.1 i
  twist : ∀ i ∈ v.twist, d + (∑ j ∈ v.need, x.2.2.2 j) + v.z x.1 i =
    e + (∑ j ∈ v.need, y.2.2.2 j) + v.z y.1 i

theorem read (h : v.reads) {d e : K} {x y : Coins Ω I J K}
    (a : v.SameView d x e y) : d = e := by
  rcases h with h | ⟨sub,j,hj,hj'⟩
  · obtain ⟨i,hi,hi'⟩ := Set.not_disjoint_iff.mp h
    have eq := a.right i hi'
    rw [a.left i hi] at eq
    exact add_right_cancel eq
  have eq : v.z x.1 j = v.z y.1 j := hj'.elim (a.plain j) (fun k => k _ _ a.raw)
  have m : (∑ i ∈ v.need, x.2.2.2 i) = ∑ i ∈ v.need, y.2.2.2 i :=
    Finset.sum_congr rfl (fun i hi => a.mask i (sub hi))
  have w := a.twist j hj
  rw [eq,m] at w
  exact add_right_cancel (add_right_cancel w)

lemma adjust (h : ¬ v.reads) (δ : K) :
    ∃ (τ : J → K) (π : Equiv.Perm Ω), (∀ j ∈ v.shown, τ j = 0) ∧
    ∀ x, v.raw x (π x) ∧ (∀ i ∈ v.plain, v.z (π x) i = v.z x i) ∧
      ∀ i ∈ v.twist, (∑ j ∈ v.need, τ j) + v.z (π x) i = v.z x i + δ := by
  classical
  have dj : Disjoint v.left v.right := by
    by_contra t
    exact h (.inl t)
  by_cases sub : ↑v.need ⊆ v.shown
  · have free (i) (hi : i ∈ v.twist) : i ∉ v.plain ∧ ¬ Known v.raw v.z i :=
      ⟨fun p => h (.inr ⟨sub,i,hi,.inl p⟩), fun p => h (.inr ⟨sub,i,hi,.inr p⟩)⟩
    by_cases t : v.twist.Nonempty
    · obtain ⟨j,hj⟩ := t
      have unique (i) (hi : i ∈ v.twist) : i = j := by
        rcases lt_trichotomy i j with l | l | l
        · exact ((free i hi).1 (v.prev j hj i l)).elim
        · exact l
        · exact ((free j hj).1 (v.prev i hi j l)).elim
      obtain ⟨π,p⟩ := ((v.decideDigit dj sub j hj).resolve_left (free j hj).2) δ
      refine ⟨0,π,by simp, fun x => ⟨(p x).1,fun i hi => ?_, fun i hi => ?_⟩⟩
      · exact (p x).2.1 i (lt_of_not_ge (fun l => (free j hj).1 (v.down i hi j l)))
      · rw [unique i hi]
        simpa using (p x).2.2
    · exact ⟨0,Equiv.refl _,by simp,fun x => ⟨v.refl _,fun _ _ => rfl,
        fun i hi => (t ⟨i,hi⟩).elim⟩⟩
  · obtain ⟨j,hj,invis⟩ := Set.not_subset.mp sub
    let τ : J → K := fun i => if i = j then δ else 0
    have val : ∑ i ∈ v.need, τ i = δ := by
      rw [Finset.sum_eq_single_of_mem j hj (fun i _ hi => by simp [τ,hi])]
      simp [τ]
    refine ⟨τ,Equiv.refl _,fun i hi => ?_, fun x =>
      ⟨v.refl _,fun _ _ => rfl,fun i _ => by rw [val,add_comm]; rfl⟩⟩
    have ne : i ≠ j := by rintro rfl; contradiction
    simp [τ,ne]

theorem hide (h : ¬ v.reads) (d e : K) :
    ∃ π : Equiv.Perm (Coins Ω I J K), ∀ x, v.SameView d x e (π x) := by
  classical
  obtain ⟨τ,π,zero,p⟩ := v.adjust h (d - e)
  let u : I → K := fun i => if i ∈ v.right then d - e else 0
  let ρ := Equiv.prodCongr π (Equiv.prodCongr (Equiv.addRight (v.slope * (d-e)))
    (Equiv.prodCongr (Equiv.addRight u) (Equiv.addRight τ)))
  refine ⟨ρ,?_⟩
  rintro ⟨x,s,r,m⟩
  change v.SameView d (x,s,r,m) e (π x,s + v.slope * (d-e),r+u,m+τ)
  refine ⟨(p x).1,?_,?_,?_,?_,fun i hi => ((p x).2.1 i hi).symm,?_⟩
  · dsimp; ring
  · intro i hi
    have t : i ∉ v.right := fun hh => h (.inl (Set.not_disjoint_iff.mpr ⟨i,hi,hh⟩))
    simp [u,t]
  · intro i hi
    simp only [Pi.add_apply,u,if_pos hi]; ring
  · intro i hi
    simp [zero i hi]
  · intro i hi
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    linear_combination - (p x).2.2 i hi

end View
end GuardedDuality
