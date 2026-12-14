import CommutingGraph.Weight

/-! A diagonal congruence for the remaining order-twelve case. -/
noncomputable section
namespace CommutingGraph
open Set Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

namespace Rows
variable (R : Rows H) [Fintype H]

lemma triangular : ∃ m : ℤ, R.walk = (∑ x, R.z x ^ 2) + 2*m ∧
    ((∀ x, 2 ∣ R.z x) → 4 ∣ m) := by
  let e := Fintype.equivFin H
  let f := fun x y => if e x < e y then R.tap x y else 0
  refine ⟨∑ x, ∑ y, f x y,?_,?_⟩
  · have h : ∀ x y, R.tap x y = (if x = y then R.z x ^2 else 0) + f x y + f y x := by
      intro x y
      unfold f
      rcases lt_trichotomy (e x) (e y) with hl|he|hg
      · have hne : x ≠ y := fun h => hl.ne (congrArg e h)
        simp [hl,hl.not_gt,hne]
      · have := e.injective he
        subst y
        simp [tap,R.loop x,pow_two]
      · have hne : x ≠ y := fun h => hg.ne (congrArg e h.symm)
        simp [hg,hg.not_gt,hne,R.tap_comm y x]
    have hb : (∑ x, ∑ y, f y x) = ∑ x, ∑ y, f x y := Finset.sum_comm
    have hc : R.walk = ∑ x, ∑ y, ((if x = y then R.z x ^2 else 0) + f x y + f y x) :=
      by unfold walk; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true] at hc
    rw [hb] at hc
    linarith
  · intro he
    apply Finset.dvd_sum
    intro x _
    apply Finset.dvd_sum
    intro y _
    have : 4 ∣ R.z x*R.z y := by
      exact mul_dvd_mul (he x) (he y)
    unfold f tap
    split_ifs <;> first | exact this | exact dvd_zero _

lemma twelve_parity (hn : Fintype.card H = 12) (ht : R.high.card = 6)
    (hd : ∀ x ∈ R.high, R.deg x = 4) : 8*R.walk ≠ (Fintype.card H:ℤ)^4 := by
  have h1 : R.z 1 = 12 := by rw [z,deg_one,hn]; rfl
  have hb (x : H) (hx : x ∈ bulk) : R.z x = if x ∈ R.high then 4 else 6 := by
    split
    next h => rw [z,hd x h];rfl
    next h =>
      have := (R.low (mem_bulk.mp hx) h).2
      unfold z;omega
  have he : ∀ x, 2 ∣ R.z x := by
    intro x
    by_cases hx : x = 1
    · rw [hx,h1];omega
    rw [hb x (mem_bulk.mpr hx)]
    split <;> omega
  have hs : (∑ x, R.z x ^2) = 12^2 + (6*16 + 5*36) := by
    rw [strip_one,h1,←Finset.sum_sdiff R.high_sub]
    have h₁ : ∀ x ∈ R.high, R.z x ^2 = 16 := by
      intro x hx; rw [hb x (R.high_sub hx),if_pos hx];norm_num
    have h₂ : ∀ x ∈ bulk \ R.high, R.z x ^2 = 36 := by
      intro x hx; rw [hb x (Finset.mem_sdiff.mp hx).1,if_neg (Finset.mem_sdiff.mp hx).2];norm_num
    rw [Finset.sum_congr rfl h₁,Finset.sum_congr rfl h₂,Finset.sum_const,Finset.sum_const,
      Finset.card_sdiff_of_subset R.high_sub,ht,bulk,Finset.card_erase_of_mem
        (Finset.mem_univ 1),Finset.card_univ,hn]
    norm_num
  obtain ⟨m,hm,hd'⟩ := R.triangular
  obtain ⟨k,hk⟩ := hd' he
  rw [hs,hk] at hm
  rw [hn]
  norm_num
  omega

end Rows

end CommutingGraph
