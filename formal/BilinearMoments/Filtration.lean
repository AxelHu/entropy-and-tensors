import BilinearMoments.Winner

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable (A : Submodule K (V →ₗ[K] X))

/-- Only the values on a mesh are needed. Its denominator may
be chosen arbitrarily, for example divisible by every possible width. -/
structure Flag (m N : ℕ) where
  at' : ℕ → Submodule K X
  start : at' 0 = ⊤
  finish : ∀ j, N ≤ j → at' j = ⊥
  best : ∀ j, Winner A m j (at' j)

variable [FiniteDimensional K V] [FiniteDimensional K X]

theorem flag_exists [Finite K] (hm : 0 < m) (hr : 0 < r)
    (hs : ∀ P, finrank K (slice A P) ≤ r * finrank K P) :
    Nonempty (Flag A m (m*r)) := by
  choose P hP using fun j => Winner.exists' A m j
  have hmr := Nat.mul_pos hm hr
  let F (j : ℕ) := if j = 0 then (⊤ : Submodule K X) else if m*r ≤ j then ⊥ else P j
  refine ⟨F,by simp [F],fun j hj => by simp [F,hj,show j ≠ 0 by omega],?_⟩
  intro j
  unfold F
  split
  · intro Q
    subst j
    rw [slice_top A]
    simpa using Nat.mul_le_mul_left m (Submodule.finrank_mono (slice_le A Q))
  split
  · rename_i hj
    intro Q
    have h := Nat.mul_le_mul_left m (hs Q)
    rw [←mul_assoc] at h
    rw [slice_bot A]
    simpa using h.trans (Nat.mul_le_mul_right _ hj)
  exact hP j

namespace Flag
variable {A} (F : Flag A m N)
def wid (j : ℕ) : ℕ := finrank K (F.at' j)
def ht (j : ℕ) : ℕ := finrank K (slice A (F.at' j))
def number (j : ℕ) := F.wid j - F.wid (j+1)
def size (j : ℕ) := F.ht j - F.ht (j+1)
def rate (j : ℕ) : ℝ := F.size j / (F.number j:ℝ)

lemma descending : Antitone F.at' := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  exact (F.best i).nested (F.best j) h

lemma wid_mono : Antitone F.wid := fun _ _ h => Submodule.finrank_mono (F.descending h)
lemma ht_mono : Antitone F.ht := fun _ _ h =>
  Submodule.finrank_mono (slice_mono A (F.descending h))

omit [FiniteDimensional K V] [FiniteDimensional K X] in
lemma bounds (i : ℕ) : i * F.number i ≤ m * F.size i ∧
    m * F.size i ≤ (i+1) * F.number i := (F.best i).step (F.best (i+1))

omit [FiniteDimensional K V] [FiniteDimensional K X] in
lemma positive (i : ℕ) : 0 ≤ F.rate i := by unfold rate; positivity

lemma mass (i : ℕ) : (F.size i:ℝ) = F.number i * F.rate i := by
  by_cases h : F.number i = 0
  · have h₀ := F.wid_mono (Nat.le_succ i)
    unfold number at h
    have he := Submodule.eq_of_le_of_finrank_eq (F.descending (Nat.le_succ i))
      (le_antisymm h₀ (Nat.sub_eq_zero_iff_le.mp h))
    rw [size,ht,ht,he,Nat.sub_self]
    simp [number,h]
  rw [rate,mul_div_cancel₀ _ (by exact_mod_cast h : (F.number i:ℝ) ≠ 0)]

end Flag


end BilinearMoments
end
