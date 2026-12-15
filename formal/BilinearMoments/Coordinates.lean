import BilinearMoments.Profile

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable (i : ι)

def coord : (V →ₗ[K] (ι → K)) →ₗ[K] Dual K V where
  toFun u := (LinearMap.proj i).comp u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def deleting (P : Submodule K (ι → K)) : Submodule K (ι → K) :=
  P ⊓ (LinearMap.proj (R:=K) (φ:=fun _ => K) i).ker

variable (A : Submodule K (V →ₗ[K] (ι → K))) (P : Submodule K (ι → K))

lemma slice_del :
    slice A P ⊓ (coord (K:=K) (V:=V) i).ker = slice A (deleting i P) := by
  apply le_antisymm
  · intro u hu
    have he : coord i u = 0 := hu.2
    exact ⟨hu.1.1,fun x => ⟨hu.1.2 x,congrArg (fun f : Dual K V => f x) he⟩⟩
  intro u hu
  exact ⟨⟨hu.1,fun x => (hu.2 x).1⟩,LinearMap.ext fun x => (hu.2 x).2⟩

lemma find_coord (h : P ≠ ⊥) : ∃ i, deleting i P < P := by
  by_contra! he
  apply h
  apply le_bot_iff.mp
  intro x hx
  rw [Submodule.mem_bot]
  funext i
  have ht : deleting i P = P := eq_of_le_of_not_lt inf_le_left (he i)
  have hx' : x ∈ deleting i P := ht.symm ▸ hx
  exact hx'.2

variable [Fintype ι] [FiniteDimensional K V]

/-- A coordinatewise rank bound propagates to every subspace of
the coefficient space. No independence between coordinates is assumed. -/
theorem pivot_bound (h : ∀ i, finrank K (A.map (coord i)) ≤ r) :
    finrank K (slice A P) ≤ r*finrank K P := by
  suffices hh : ∀ n, ∀ Q : Submodule K (ι → K), finrank K Q ≤ n → finrank K (slice A Q) ≤ r*finrank K Q from
    hh _ P le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hn
    by_cases hq : Q = ⊥
    · rw [hq,slice_bot,finrank_bot]
      exact Nat.zero_le _
    obtain ⟨j,hj⟩ := find_coord Q hq
    have hd := Submodule.finrank_lt_finrank_of_lt hj
    have ht := ih _ (hd.trans_le hn) (deleting j Q) le_rfl
    have he := FactorialThreshold.image_cost (coord j) (slice A Q)
    rw [slice_del] at he
    have hx := (Submodule.finrank_mono
      (Submodule.map_mono (slice_le A Q) (f:=coord j))).trans (h j)
    have hw := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hd)
    rw [Nat.mul_succ] at hw
    omega


end BilinearMoments
end
