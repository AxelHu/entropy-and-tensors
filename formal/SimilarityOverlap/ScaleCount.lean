import SimilarityOverlap.Dissociation

/-! Polynomially many lacunary values via bounded integer arrays and arbitrary real evaluation. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

namespace Scales
variable {v : ℤ → ℝ} {S : Finset ℤ}

variable {I : Type*}

/-- Coefficients of chosen representatives, e.g. of monomials in
the original parameters. No independence of the real values. -/
structure Table (v : ℤ → ℝ) (S : Finset ℤ) (I : Type*) (H : ℕ) where
  coeff : ℤ → I → ℤ
  eval : (I → ℤ) →+ ℝ
  value : ∀ i ∈ S, eval (coeff i) = v i
  bound : ∀ i ∈ S, ∀ j, |coeff i j| ≤ H

variable {H : ℕ} (A : Table v S I H)

def Table.restrict {T : Finset ℤ} (h : T ⊆ S) : Table v T I H where
  coeff := A.coeff
  eval := A.eval
  value i hi := A.value i (h hi)
  bound i hi := A.bound i (h hi)

lemma Table.sum_bound {s : Finset ℤ} (hs : s ⊆ S) (j : I) :
    |(∑ i ∈ s, A.coeff i) j| ≤ ((S.card * H : ℕ) : ℤ) := by
  rw [sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (H : ℤ) (fun i hi => A.bound _ (hs hi) j)).trans ?_
  rw [nsmul_eq_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

lemma Table.decode {s : Finset ℤ} (hs : s ⊆ S) :
    A.eval (∑ i ∈ s, A.coeff i) = ∑ i ∈ s, v i := by
  rw [map_sum]
  exact sum_congr rfl fun i hi => A.value i (hs hi)

variable [Fintype I]
include A in
lemma Table.count (h : Lacunary v S) : 2^S.card ≤ (2*(S.card * H)+1)^Fintype.card I := by
  let n := S.card * H
  let C := Fintype.piFinset (fun _ : I => Icc (-(n:ℤ)) (n:ℤ))
  have hi : S.powerset.card ≤ C.card := by
    refine card_le_card_of_injOn (fun s => ∑ i ∈ s, A.coeff i) ?_ ?_
    · exact fun s hs => Fintype.mem_piFinset.mpr fun j =>
        mem_Icc.mpr (abs_le.mp (A.sum_bound (mem_powerset.mp hs) j))
    intro s hs t ht he
    refine h.inj hs ht ?_
    change ∑ i ∈ s, v i = ∑ i ∈ t, v i
    rw [←A.decode (mem_powerset.mp hs),←A.decode (mem_powerset.mp ht)]
    exact congrArg A.eval he
  have hc : C.card = (2*n + 1) ^ Fintype.card I := by
    simp only [C,Fintype.card_piFinset,Int.card_Icc,prod_const,card_univ]
    congr 1
    omega
  rwa [hc,card_powerset] at hi

include A in
theorem Table.bound_card {M L : ℕ} (h : Lacunary v S)
    (hm : S.card ≤ 2^M) (hl : H ≤ 2^L) :
    S.card ≤ (M+L+2)*Fintype.card I := by
  have hh := Nat.mul_le_mul hm hl
  rw [←pow_add] at hh
  have hh' : 2*(S.card*H)+1 ≤ 2^(M+L+2) := by
    rw [pow_add _ (M+L)]
    have hp : 0 < (2:ℕ)^(M+L) := by positivity
    omega
  rw [←Nat.pow_le_pow_iff_right (a := 2) (by norm_num),pow_mul]
  exact (A.count h).trans (Nat.pow_le_pow_left hh' _)


end Scales

end SimilarityOverlap
