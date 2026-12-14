import CommutingGraph.Weight

/-! An exact identity for the cost of rows of index above two. -/
noncomputable section
namespace CommutingGraph
open Set Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

namespace Rows
variable (R : Rows H) [Fintype H]

def loss (n d : ℤ) := n^3 + 6*n^2 - 16*n*d - 8*(d-1)*d^2

def bill (x : H) := loss (Fintype.card H) (R.z x)

def budget (n : ℤ) := n^2*(5*n+2)

lemma bulk_size : ((bulk (H:=H)).card : ℤ) = Fintype.card H - (1:ℤ) := by
  have h := Fintype.card_pos (α:=H)
  rw [bulk,Finset.card_erase_of_mem (Finset.mem_univ 1),Finset.card_univ]
  omega

lemma no_charge {x : H} (hx : x ∈ bulk) (ht : x ∉ R.high) : R.bill x = 0 := by
  have he : (2:ℤ)*R.z x = Fintype.card H := by
    unfold z
    exact_mod_cast (R.low (mem_bulk.mp hx) ht).2
  rw [bill,loss,←he]
  ring

lemma bill_sum :
    ∑ x ∈ R.high, R.bill x =
      (Fintype.card H - (1:ℤ)) * ((Fintype.card H:ℤ)^3 + 6*(Fintype.card H:ℤ)^2)
      - 16 * ∑ x ∈ bulk, (R.z x * Fintype.card H)
      - 8 * ∑ x ∈ bulk, (R.z x - 1)*R.z x^2 := by
  rw [Finset.sum_subset R.high_sub (fun _ hx ht => R.no_charge hx ht)]
  have he (x : H) : R.bill x =
      ((Fintype.card H:ℤ)^3 + 6*(Fintype.card H:ℤ)^2) -
      16*(R.z x * Fintype.card H) - 8*((R.z x - 1)*R.z x^2) := by
    unfold bill loss;ring
  simp only [he,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,bulk_size]

lemma balance (h : 8*R.walk = (Fintype.card H:ℤ)^4) :
    (∑ x ∈ R.high, R.bill x) + 4*R.gaps = budget (Fintype.card H) := by
  rw [bill_sum,gap_identity,budget]
  rw [walk_split] at h
  linarith

lemma bill_cap (h : 8*R.walk = (Fintype.card H:ℤ)^4) :
    (∑ x ∈ R.high, R.bill x) ≤ budget (Fintype.card H) := by
  linarith only [R.gap_nonneg,R.balance h]

lemma gap_zero (ht : ∀ x ∈ R.high, R.deg x = 2) : R.gaps = 0 := by
  have hnone : ∀ x ∈ R.high, ∀ y ∈ R.C x, y ≠ 1 → x = y := by
    intro x hx y hy hy'
    have hn := mem_bulk.mp (R.high_sub hx)
    have he : R.neighbors x = {x,1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        have : b = x ∨ b = 1 := by simpa using hb
        rcases this with rfl | rfl
        · exact R.mem_neighbors.mpr (R.loop _)
        · exact R.mem_neighbors.mpr (one_mem _)
      · rw [count_neighbors,ht x hx,Finset.card_pair hn]
    have hm : y ∈ R.neighbors x := R.mem_neighbors.mpr hy
    simpa [he,hy',eq_comm] using hm
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  split
  next h =>
    have he : R.z x = R.z y := by
      by_cases tx : x ∈ R.high
      · rw [hnone x tx y h (mem_bulk.mp hy)]
      by_cases ty : y ∈ R.high
      · rw [hnone y ty x (R.symm h) (mem_bulk.mp hx)]
      have := (R.low (mem_bulk.mp hx) tx).2
      have := (R.low (mem_bulk.mp hy) ty).2
      unfold z;omega
    simp [he]
  exact rfl

end Rows

end CommutingGraph
