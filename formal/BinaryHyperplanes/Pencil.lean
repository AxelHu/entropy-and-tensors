import BinaryHyperplanes.Parity

/-! Constrained determinant moments of a symmetric binary pencil. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module
variable {W : Type*} [AddCommGroup W] [Module K W]
  [Fintype (Dual K W)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → ι → W}

def term (w : ι → ι → W) (i j : ι) (σ : Equiv.Perm ι) (c : Dual K W) : K :=
  ((1+c (w i i))*(1+c (w j j))) * ∏ k, c (w (σ k) k)

def pencil (w : ι → ι → W) (c : Dual K W) : Matrix ι ι K :=
  Matrix.of fun i j => c (w i j)

theorem terms (w : ι → ι → W) (i j : ι) :
    (∑ c : Dual K W, ((1+c (w i i))*(1+c (w j j))) * (pencil w c).det) =
      ∑ σ, ∑ c, term w i j σ c := by
  rw [sum_comm (f := fun σ c => term w i j σ c)]
  apply sum_congr rfl
  intro c _
  rw [Matrix.det_apply',mul_sum]
  apply sum_congr rfl
  intro σ _
  have h : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
    · simp [e]
    · simp only [e,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one]
      exact (neg_eq_iff_add_eq_zero.mpr (twice 1))
  rw [h,one_mul]
  rfl

variable (symm : ∀ i j, w i j = w j i)
include symm

omit [Fintype (Dual K W)] [DecidableEq ι] in
theorem reverse (i j : ι) (σ : Equiv.Perm ι) (c : Dual K W) :
    term w i j σ c = term w i j σ⁻¹ c := by
  unfold term
  congr 1
  apply Fintype.prod_equiv σ
  intro k
  rw [show σ⁻¹ (σ k) = k from σ.symm_apply_apply k, symm]

theorem cheap (dim : finrank K W = Fintype.card ι + 1)
    (i j : ι) (σ : Equiv.Perm ι) (s : Finset ι)
    (eff : ∀ k, k ∈ s ∨ (σ k ∈ s ∧ σ (σ k) = k))
    (size : #s + #{i,j} ≤ Fintype.card ι) :
    ∑ c, term w i j σ c = 0 := by
  classical
  let a := s.image (fun k => w (σ k) k)
  let b := ({i,j} : Finset ι).image (fun k => w k k)
  have small : #(a ∪ b) < finrank K W := by
    rw [dim]
    exact Nat.lt_succ_of_le ((card_union_le _ _).trans
      ((Nat.add_le_add card_image_le card_image_le).trans size))
  apply parity _ small
  intro c d h
  have e (k : ι) (hk : k ∈ s) : c (w (σ k) k) = d (w (σ k) k) :=
    h _ (mem_union_left _ (mem_image_of_mem _ hk))
  have g (k : ι) (hk : k ∈ ({i,j} : Finset ι)) : c (w k k) = d (w k k) :=
    h _ (mem_union_right _ (mem_image_of_mem _ hk))
  unfold term
  rw [g i (by simp),g j (by simp)]
  congr 1
  apply prod_congr rfl
  intro k _
  rcases eff k with u|⟨u,v⟩
  · exact e k u
  · rw [symm]
    simpa only [v] using e (σ k) u
end BinaryHyperplanes
