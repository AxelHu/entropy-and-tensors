import ValuedHulls.Hulls
import Mathlib.Tactic.Ring

/-! Eliminate one coordinate at a maximal pivot, counting the pivot as an extra hit. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Pivot

variable {E D K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (ν : Valuation K Γ) (v : E → D → K)

def Lin (S : Finset E) (x : E) :=
  ∃ t : E → K, (∀ e, ν (t e) ≤ 1) ∧ ∀ i, ∑ e ∈ S, v e i * t e = v x i

def ratio (i : D) (j x : E) := v x i / v j i

def residual (i : D) (j x : E) (k : D) := v x k - v j k * ratio v i j x

def proj (i : D) (j x : E) (k : {k : D // k ≠ i}) := residual v i j x k.val

lemma self {S : Finset E} {x : E} (hx : x ∈ S) : Lin ν v S x := by
  refine ⟨fun y => if x = y then 1 else 0,?_,?_⟩
  · intro y; dsimp; split <;> simp
  intro i
  simp [mul_ite,hx]

variable {ν v} {X S : Finset E} {i : D} {j x : E}

lemma reduce (h : ν (v x i) ≤ ν (v j i)) :
    ν (ratio v i j x) ≤ 1 ∧ residual v i j x i = 0 := by
  by_cases he : v j i = 0
  · have hz : v x i = 0 := by
      rw [he,ν.map_zero] at h
      exact ν.zero_iff.mp (le_zero_iff.mp h)
    simp [residual,ratio,he,hz]
  rw [ratio,ν.map_div,div_le_one₀ (ν.pos_iff.mpr he)]
  exact ⟨h,by rw [residual,ratio,mul_div_cancel₀ _ he,sub_self]⟩

lemma extend [DecidableEq E] (hmax : ∀ y ∈ X, ν (v y i) ≤ ν (v j i))
    (hs : S ⊆ X.erase j) (hx : x ∈ X) (hh : Lin ν (proj v i j) S x) :
    Lin ν v (insert j S) x := by
  obtain ⟨t,ht,he⟩ := hh
  have hr (k : D) : ∑ y ∈ S, residual v i j y k * t y = residual v i j x k := by
    by_cases hk : k = i
    · subst k
      rw [(reduce (hmax x hx)).2]
      exact sum_eq_zero fun y hy => by
        rw [(reduce (hmax y (mem_of_mem_erase (hs hy)))).2,zero_mul]
    exact he ⟨k,hk⟩
  let a := ratio v i j x - ∑ y ∈ S, ratio v i j y * t y
  have ha : ν a ≤ 1 := by
    refine (ν.map_sub _ _).trans (max_le (reduce (hmax _ hx)).1 (ν.map_sum_le ?_))
    intro y hy
    rw [ν.map_mul]
    exact mul_le_one' (reduce (hmax _ (mem_of_mem_erase (hs hy)))).1 (ht y)
  refine ⟨Function.update t j a,?_,?_⟩
  · intro y
    by_cases h : y = j
    · subst y; simpa using ha
    simp [h,ht]
  intro k
  have hj : j ∉ S := fun h => (mem_erase.mp (hs h)).1 rfl
  rw [sum_insert hj,Function.update_self]
  have hb : ∑ e ∈ S, v e k * Function.update t j a e = ∑ e ∈ S, v e k * t e := by
    exact sum_congr rfl fun e h => by rw [Function.update_of_ne (mem_erase.mp (hs h)).1]
  rw [hb]
  have h := hr k
  simp only [residual,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum] at h
  unfold a
  rw [← sub_add_cancel (v x k) (v j k * ratio v i j x), ← h]
  ring

end Pivot

end ValuedHulls
