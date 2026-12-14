import CommutingGraph.Gap
import GroupCompression.Reduction

/-! Connecting one free edge to the usual commuting probability. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

def chance (x : H) := size (centralizer {x}) / size (⊤ : Subgroup H)

lemma chance_row (x : H) :
    (𝔼 y : H, if ⁅x,y⁆ = 1 then (1:ℝ) else 0) = chance x := by
  rw [chance,←central_count,Fintype.expect_eq_sum_div_card]
  simp only [fixedRow,cells_top,size,Finset.card_univ,←Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one]

lemma chance_cp : (𝔼 x : H, chance x) = (commProb H : ℝ) := by
  have hc (x : H) : centralizer {x} = GroupCompression.clan x := by
    ext y
    rw [mem_centralizer_singleton_iff,GroupCompression.clan_iff,commute_iff_eq,eq_comm]
  rw [Fintype.expect_eq_sum_div_card,GroupCompression.cpReal,
    Nat.card_congr (GroupCompression.splitPairs H),Nat.card_sigma,Nat.cast_sum]
  simp only [chance,hc,size,cells_card,Nat.card_eq_fintype_card,
    Fintype.card_congr (Subgroup.topEquiv (G:=H)).toEquiv,div_eq_mul_inv,←Finset.sum_mul]
  ring

lemma chance_mul (x : H) : chance x * (centralizer {x}).index = 1 := by
  have hp := size_pos (⊤ : Subgroup H)
  rw [chance,div_mul_eq_mul_div,div_eq_iff hp.ne',one_mul,mul_comm]
  rw [size,size,cells_card,cells_card,←Nat.cast_mul,Subgroup.index_mul_card]
  exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (Subgroup.topEquiv (G:=H)).toEquiv).symm

lemma chance_le (x : H) : chance x ≤ 1 :=
  (div_le_one (size_pos _)).mpr (size_mono le_top)

lemma chance_pos (x : H) : 0 < chance x :=
  div_pos (size_pos _) (size_pos _)

variable {V : Type*} [DecidableEq V] [Fintype V] {E : Finset (V × V)}

lemma density_le_cp (he : E.Nonempty) (hs : Simple E) : density H E ≤ (commProb H : ℝ) := by
  obtain ⟨⟨i,j⟩,hij⟩ := he
  have hn : i ≠ j := by rintro rfl;exact hs _ hij hij
  rw [←chance_cp]
  simp only [←chance_row]
  rw [←edge_mean hn (fun x y : H => if ⁅x,y⁆ = 1 then (1:ℝ) else 0)]
  exact Finset.expect_le_expect fun f _ => by
    by_cases h : holds ⊥ E f
    · simp [h,Subgroup.mem_bot.mp (h _ hij)]
    simp [h]
    split <;> simp

end CommutingGraph
