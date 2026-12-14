import SliceDescent.Split
import Mathlib.Data.Finset.SymmDiff

/-! A small family of subsets and a quantitative estimate. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {I : Type*} [DecidableEq I] [Fintype I]

def low (I : Type*) [DecidableEq I] [Fintype I] :=
  (univ : Finset (Finset I)).filter fun A => 3*A.card ≤ Fintype.card I

theorem few_low (m : ℕ) : (low (Fin (3*m))).card * 4^m ≤ 27^m := by
  let S := low (Fin (3*m))
  have h : ∑ _ ∈ S, 4^m ≤ ∑ A ∈ S, (2:ℕ)^(3*m - A.card) := by
    apply sum_le_sum
    intro A hA
    have hA' := (mem_filter.mp hA).2
    rw [Fintype.card_fin] at hA'
    rw [show 4=2^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [sum_const,smul_eq_mul] at h
  apply h.trans
  have hs : S ⊆ (univ : Finset (Fin (3*m))).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  apply (sum_le_sum_of_subset hs).trans
  have e := sum_pow_mul_eq_add_pow (1:ℕ) 2 (univ : Finset (Fin (3*m)))
  rw [card_univ,Fintype.card_fin,pow_mul] at e
  simpa only [one_pow,one_mul] using e.le

def picks (e : I → Option (Fin 3)) (i : Fin 3) :=
  univ.filter fun j => e j = some i

lemma short_slot (e : I → Option (Fin 3)) : ∃ i, picks e i ∈ low I := by
  have h : ∑ i : Fin 3, (picks e i).card ≤ Fintype.card I := by
    have he := sum_card_fiberwise_eq_card_filter (univ : Finset I)
      (univ.image (some : Fin 3 → Option (Fin 3))) e
    rw [sum_image (by exact fun _ _ _ _ h => Option.some.inj h)] at he
    exact he.le.trans (card_le_univ _)
  rw [Fin.sum_univ_three] at h
  by_contra! hc
  simp [low] at hc
  have := hc 0
  have := hc 1
  have := hc 2
  omega

lemma growth (R : ℕ) : ∃ m : ℕ, (3*R)*27^m < 32^m := by
  have h (m : ℕ) : (27+m)*27^m ≤ 27*32^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_succ]
      nlinarith [show 0 ≤ 27^m by positivity, show 0 ≤ m * 27^m by positivity]
  let m := 27*(3*R)
  have lt : 27*(3*R)*27^m < (27+m)*27^m := Nat.mul_lt_mul_of_pos_right
    (show 27*(3*R) < 27 + m by unfold m; omega) (by positivity)
  rw [mul_assoc] at lt
  exact ⟨m,lt_of_mul_lt_mul_left (lt.trans_le (h m)) (by decide)⟩

end
end SliceDescent
