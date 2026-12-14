import CommutingGraph.Loss

/-! At probability one eighth, at most seven rows can have index above two.
If all such indices are four, there are at most five. -/
noncomputable section
namespace CommutingGraph
open Set Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

namespace Rows
variable (R : Rows H) [Fintype H]

lemma loss_three (n d : ℤ) (hd : 0 ≤ d) (hn : 3*d ≤ n) :
    n^2*(19*n+42) ≤ 27*loss n d := by
  have hn' : 0 ≤ n := by omega
  have hf : 0 ≤ 15*n-9*d := by omega
  have he : 27*loss n d - n^2*(19*n+42) =
      8*(n-3*d)*(n^2+3*n*d+9*d^2+(15*n-9*d)) := by unfold loss;ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by positivity)

lemma loss_four (n d : ℤ) (hn : 4*d = n) :
    n^2*(7*n+20) = 8*loss n d := by
  subst n; unfold loss; ring

lemma three {x : H} (hx : x ∈ R.high) : 3*R.deg x ≤ Fintype.card H := by
  rw [←R.rank_deg x]
  exact Nat.mul_le_mul_right _ (R.mem_high.mp hx)

lemma sum_cap (h : 8*R.walk = (Fintype.card H:ℤ)^4)
    {a b : ℤ} (ha : 0 ≤ a) (hl : ∀ x ∈ R.high, b ≤ a*R.bill x) :
    (R.high.card:ℤ) * b ≤ a*budget (Fintype.card H) := by
  have he := Finset.sum_le_sum hl
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_left (R.bill_cap h) ha)

lemma high_cap (h : 8*R.walk = (Fintype.card H:ℤ)^4) : R.high.card ≤ 7 := by
  let n : ℤ := Fintype.card H
  have hn : 0 < n := by unfold n; positivity
  have h₀ := R.sum_cap h (a:=27) (b:=n^2*(19*n+42)) (by norm_num) fun x hx =>
    loss_three _ _ (by unfold z;positivity) (by unfold z n;exact_mod_cast R.three hx)
  by_contra! he
  have h₁ : (8:ℤ) ≤ R.high.card := by omega
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ n^2*(19*n+42) by positivity)).trans h₀
  change 8*(n^2*(19*n+42)) ≤ 27*budget n at h₂
  unfold budget at h₂
  linarith only [h₂,show 0 < n^2 by positivity,show 0 < n^3 by positivity]

lemma four_cap (h : 8*R.walk = (Fintype.card H:ℤ)^4)
    (hh : ∀ x ∈ R.high, R.rank x = 4) : R.high.card ≤ 5 := by
  let n : ℤ := Fintype.card H
  have hn : 0 < n := by unfold n; positivity
  have he (x : H) (hx : x ∈ R.high) : n^2*(7*n+20) ≤ 8*R.bill x := by
    refine (loss_four _ _ ?_).le
    have := R.rank_deg x
    rw [hh x hx] at this
    unfold z n
    exact_mod_cast this
  have h₀ := R.sum_cap h (by norm_num) he
  by_contra! ht
  have h₁ : (6:ℤ) ≤ R.high.card := by omega
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ n^2*(7*n+20) by positivity)).trans h₀
  change 6*(n^2*(7*n+20)) ≤ 8*budget n at h₂
  unfold budget at h₂
  linarith only [h₂,show 0 < n^2 by positivity,show 0 < n^3 by positivity]

lemma nontrivial_high (h : 8*R.walk = (Fintype.card H:ℤ)^4) : R.high.Nonempty := by
  by_contra! he
  have e := R.balance h
  have hz := R.gap_zero (by simp [he])
  rw [he,Finset.sum_empty,hz,mul_zero,add_zero,budget] at e
  exact (show 0 < (Fintype.card H:ℤ)^2*(5*Fintype.card H+2) by positivity).ne e

end Rows

end CommutingGraph
