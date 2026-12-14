import Mathlib.Data.Nat.Prime.Basic
import CommutingGraph.Scarcity
import CommutingGraph.Parity

/-! The path probability cannot equal one eighth. -/
noncomputable section
namespace CommutingGraph
open Set Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

namespace Rows
variable (R : Rows H) [Fintype H]

lemma twelve (h : 8*R.walk = (Fintype.card H:ℤ)^4)
    (hn : Fintype.card H = 12) : False := by
  have hu := R.bill_cap h
  rw [hn,budget] at hu
  norm_num at hu
  have hb (x : H) (hx : x ∈ R.high) : 1440 ≤ R.bill x ∧ (R.deg x = 4 ∨ 1872 ≤ R.bill x) := by
    have hl := R.deg_lb (mem_bulk.mp (R.high_sub hx))
    have hh := R.three hx
    have hc : R.deg x = 2 ∨ R.deg x = 3 ∨ R.deg x = 4 := by omega
    rcases hc with h'|h'|h' <;> norm_num [bill,loss,z,hn,h']
  have he := Finset.sum_le_sum (s:=R.high) fun x hx => (hb x hx).1
  rw [Finset.sum_const,nsmul_eq_mul] at he
  have hd := R.half h
  have ht : R.high.card = 6 := by omega
  refine R.twelve_parity hn ht ?_ h
  intro x hx
  have hl := Finset.sum_le_sum (s:=R.high.erase x) fun y hy =>
    (hb y (Finset.mem_erase.mp hy).2).1
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hx,ht] at hl
  rw [←Finset.sum_erase_add _ _ hx] at hu
  have := (hb x hx).2
  norm_num at hl
  omega

lemma size_choices (h : 8*R.walk = (Fintype.card H:ℤ)^4) :
    Fintype.card H = 6 ∨ Fintype.card H = 8 ∨ Fintype.card H = 10 ∨
      Fintype.card H = 12 ∨ Fintype.card H = 14 := by
  obtain ⟨x,hx⟩ := R.nontrivial_high h
  have hl := R.deg_lb (mem_bulk.mp (R.high_sub hx))
  have ha := R.three hx
  have hb := R.size_cap h
  have h₀ : (2:ℤ) ∣ (Fintype.card H:ℤ)^4 := ⟨4*R.walk,by linarith⟩
  rw [←Int.natCast_pow] at h₀
  have hm := (Int.natCast_dvd_natCast (m:=2)).mp h₀
  have := Nat.prime_two.dvd_of_dvd_pow hm
  omega

theorem obstruction : 8*R.walk ≠ (Fintype.card H:ℤ)^4 := by
  intro h
  have hn := R.size_choices h
  have hx : Fintype.card H ≠ 12 := R.twelve h
  have h₂ (x : H) (hh : x ∈ R.high) : R.deg x = 2 := by
    have hl := R.deg_lb (mem_bulk.mp (R.high_sub hh))
    have ha := R.three hh
    have he := R.rank_deg x
    have hc : R.deg x = 2 ∨ R.deg x = 3 ∨ R.deg x = 4 := by omega
    rcases hc with hd|hd|hd
    · exact hd
    · rw [hd] at he
      rcases hn with hn|hn|hn|hn|hn <;> omega
    · rw [hd] at he
      rcases hn with hn|hn|hn|hn|hn <;> omega
  have e := R.balance h
  have hl : ∀ x ∈ R.high, R.bill x = loss (Fintype.card H) 2 := by
    intro x he; rw [bill,z,h₂ x he]; rfl
  rw [Finset.sum_congr rfl hl,Finset.sum_const,nsmul_eq_mul,R.gap_zero h₂] at e
  rcases hn with he|he|he|he|he <;> norm_num [budget,loss,he] at e <;> omega

#print axioms obstruction

end Rows

end CommutingGraph
