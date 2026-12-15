import ExteriorSieve.Sieve
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

noncomputable section
namespace ExteriorSieve
open Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {s t : Finset ι} {f : Finset ι → ℝ}
  {i : ι} {a b : ℝ} {G F : Finset ι → Prop}

def baseFlux (G : Finset ι → Prop) (a : ℝ) :=
  ∑ e : Edge ι, if boundary G e then (3:ℝ)^e.1.card * a^(enlarged e).card else 0

def badMass (F : Finset ι → Prop) (a : ℝ) :=
  ∑ t, if F t then (6*a)^t.card else 0

omit [Fintype ι] in
lemma outside (h : boundary G (s,i)) : i ∉ s := by
  intro z
  exact h.2 (by simpa [enlarged,insert_eq_of_mem z] using h.1)

lemma flip_cost (f : Finset ι → ℝ) :
    (∑ e : Edge ι, if e.2 ∉ e.1 then f (enlarged e) else 0) =
      ∑ t : Finset ι, t.card * f t := by
  rw [Fintype.sum_prod_type,sum_comm]
  have e (i : ι) :
      (∑ s : Finset ι, if i ∉ s then f (insert i s) else 0) =
      ∑ s : Finset ι, if i ∈ s then f s else 0 := by
    rw [←sum_filter,←sum_filter]
    apply sum_bij' (fun s _ => insert i s) (fun t _ => t.erase i)
    case hi => simp
    case hj => simp
    case left_neg => intro s hs;exact erase_insert (mem_filter.mp hs).2
    case right_neg => intro s hs;exact insert_erase (mem_filter.mp hs).2
    case h => intros;rfl
  simp only [enlarged,e]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [←sum_filter]
  simp

lemma three_six (t : ℕ) : (t : ℝ) * 3^(t-1) ≤ 6^t := by
  have e : (t : ℝ) ≤ 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  calc
    _ ≤ 2^t * 3^t := mul_le_mul e (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (by positivity) (by positivity)
    _ = _ := by rw [←mul_pow];norm_num

lemma flux_bad (ha : 0 ≤ a)
    (h : ∀ e, boundary G e → F (enlarged e)) : baseFlux G a ≤ badMass F a := by
  let f (t : Finset ι) := if F t then (3:ℝ)^(t.card-1) * a^t.card else 0
  have h₀ (t) : 0 ≤ f t := by unfold f; split <;> positivity
  refine le_trans ?_ (le_trans (flip_cost f).le ?_)
  · apply sum_le_sum
    rintro ⟨s,i⟩ _
    by_cases hb : boundary G (s,i)
    · have ni := outside hb
      rw [if_pos hb,if_pos ni]
      unfold f
      rw [if_pos (h _ hb)]
      simp [enlarged,card_insert_of_notMem ni]
    rw [if_neg hb]
    split
    · exact h₀ _
    · rfl
  · apply sum_le_sum
    intro t _
    unfold f
    split
    · rw [←mul_assoc,mul_pow]
      exact mul_le_mul_of_nonneg_right (three_six _) (by positivity)
    · simp

end ExteriorSieve
end
