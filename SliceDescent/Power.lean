import Mathlib.RingTheory.PowerBasis

/-! Coefficients in a power basis, without a separability assumption. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (b : PowerBasis K L)

def digit (j : ℕ) : L →ₗ[K] K :=
  if h : j < b.dim then b.basis.coord ⟨j,h⟩ else 0

lemma digit_stop {j : ℕ} (h : b.dim ≤ j) (x : L) : digit b j x = 0 := by
  simp [digit,not_lt.mpr h]

lemma digit_pow {j : ℕ} (h : j < b.dim) (k : ℕ) :
    digit b k (b.gen^j) = if k = j then 1 else 0 := by
  have eq : b.gen^j = b.basis ⟨j,h⟩ := (b.basis_eq_pow ⟨j,h⟩).symm
  rw [eq,digit]
  split
  · rename_i hk
    change b.basis.repr (b.basis ⟨j,h⟩) ⟨k,hk⟩ = _
    rw [Basis.repr_self,Finsupp.single_apply]
    simp [eq_comm]
  · rename_i hk
    simp [show k ≠ j by omega]

def Fits (a : ℕ) (x : L) : Prop := ∀ k, a < k → digit b k x = 0

lemma expansion (x : L) :
    ∑ i : Fin b.dim, digit b i x • b.gen^i.val = x := by
  have h := b.basis.sum_repr x
  conv_rhs => rw [← h]
  exact sum_congr rfl fun i _ => by
    rw [digit,dif_pos i.isLt, b.basis_eq_pow]
    rfl

lemma digit_sep (x : L) (h : ∀ j, digit b j x = 0) : x = 0 := by
  have e := expansion b x
  simpa [h] using e.symm

lemma digit_mul {a c : ℕ} {x y : L} (hx : Fits b a x) (hy : Fits b c y)
    (hs : a+c < b.dim) {k : ℕ} (hk : a+c ≤ k) :
    digit b k (x*y) = if k = a+c then digit b a x * digit b c y else 0 := by
  let ia : Fin b.dim := ⟨a,by omega⟩
  let ic : Fin b.dim := ⟨c,by omega⟩
  conv_lhs => rw [← expansion b x, ← expansion b y, sum_mul, map_sum]
  rw [Fintype.sum_eq_single ia]
  · rw [mul_sum,map_sum,Fintype.sum_eq_single ic]
    · dsimp only [ia,ic]
      rw [smul_mul_assoc,mul_smul_comm,← pow_add,map_smul,map_smul,digit_pow b hs]
      simp [smul_eq_mul,mul_ite]
    · intro j hj
      by_cases hyper : c < j.val
      · rw [hy _ hyper,zero_smul,mul_zero,map_zero]
      · have ne : j.val ≠ c := fun e => hj (Fin.ext e)
        change digit b k ((_ • b.gen^a) * _) = _
        rw [smul_mul_assoc,mul_smul_comm,← pow_add,map_smul,map_smul,
            digit_pow b (show a+j.val < b.dim by omega), if_neg (by omega),smul_zero,smul_zero]
  · intro i hi
    by_cases hyper : a < i.val
    · rw [hx _ hyper,zero_smul,zero_mul,map_zero]
    · have ne : i.val ≠ a := fun e => hi (Fin.ext e)
      rw [mul_sum,map_sum]
      apply sum_eq_zero
      intro j _
      by_cases hj : c < j.val
      · rw [hy _ hj,zero_smul,mul_zero,map_zero]
      · rw [smul_mul_assoc,mul_smul_comm,← pow_add,map_smul,map_smul,
            digit_pow b (show i.val+j.val < b.dim by omega), if_neg (by omega),smul_zero,smul_zero]

end
end SliceDescent
