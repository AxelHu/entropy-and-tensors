import CommutingGraph.Fiber

/-! Only labels with no unit-coordinate witness can contribute to the single-edge error. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

lemma errorRow_le (N A : Subgroup H) (x : H) : errorRow N A x ≤ size A := by
  have hf : (fixedRow A x).card ≤ (cells A).card := Finset.card_filter_le _ _
  rw [row_exact]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans (Nat.cast_le.mpr hf)
  have := size_pos N
  exact sub_le_self _ (by positivity)

namespace Heis
variable {n k : ℕ} [NeZero n]

def rare (n k : ℕ) [NeZero n] :=
  Finset.univ.filter (fun x : Heis n k => ∀ i, x.x i ≠ 1)

def digits (n : ℕ) [NeZero n] := Fintype.card {t : ZMod n // t ≠ 1}

lemma digits_lt (n : ℕ) [NeZero n] : digits n < n := by
  exact (Fintype.card_subtype_lt (p:=fun t : ZMod n => t ≠ 1) (x:=1) (by simp)).trans_eq
    (ZMod.card _)

lemma rare_card (n k : ℕ) [NeZero n] :
    (rare n k).card ≤ digits n ^ k * n ^ k * n := by
  let f (x : ↥(rare n k)) :=
    ((fun i => (⟨x.val.x i,(Finset.mem_filter.mp x.property).2 i⟩ :
      {t : ZMod n // t ≠ 1})),x.val.y,x.val.z)
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Heis.ext
    · exact funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst he) i)
    · exact congrArg (fun p => p.2.1) he
    exact congrArg (fun p => p.2.2) he
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,digits,mul_assoc] using Fintype.card_le_of_injective _ hf

lemma rare_bound (n k : ℕ) [NeZero n] :
    normed (vertical n k) ⊤ ⊤ ≤ ((digits n:ℝ) / n)^k := by
  let N := vertical n k
  have hs : raw N ⊤ ⊤ ≤ (rare n k).card * size (⊤ : Subgroup (Heis n k)) := by
    have he : raw N ⊤ ⊤ = ∑ x ∈ rare n k, errorRow N ⊤ x := by
      rw [raw,cells_top]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [rare,Finset.mem_filter,Finset.mem_univ,true_and] at hx
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      exact errorRow_zero (row_onto hi)
    rw [he,←nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun _ _ => errorRow_le _ _ _
  have hp := size_pos (⊤ : Subgroup (Heis n k))
  rw [normed,div_le_iff₀ hp,div_le_iff₀ hp]
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  rw [size,cells_top,Finset.card_univ,Fintype.card_congr coord,Fintype.card_prod,order,ZMod.card]
  push_cast
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hb : ((rare n k).card:ℝ) ≤ (digits n:ℝ)^k * (n:ℝ)^k * n := by
    exact_mod_cast rare_card n k
  exact hb.trans_eq (by rw [div_pow];field_simp)

end Heis

end CommutingGraph
