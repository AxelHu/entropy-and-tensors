import PlaneDiameter.Guide

/-! A rounding lemma for the simplex, including the reflected small triangles. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def Mesh (m : ℕ) (k : Param) := Triangle k ∧ ∀ j, ∃ n : ℕ, k j = (n:ℝ)/m

def Cell (m : ℕ) (k : Param) := ∃ (g : Fin 3 → Param) (w : Param),
  Local k g w (1/(m:ℝ)) ∧ ∀ i, Mesh m (g i)

lemma tile_from {m : ℕ} (hm : 0 < m) {k : Param} {w : Param}
    (hw : Law w) (r : Fin 3 → Fin 3 → ℕ)
    (ht : ∀ i, ∑ j, (r i j:ℝ) = m)
    (hc : ∀ j, avg w (fun i => (r i j:ℝ)) = m*k j)
    (hd : ∀ j i l, |(r i j:ℝ)-r l j| ≤ 1) : Cell m k := by
  let g : Fin 3 → Param := fun i j => (r i j:ℝ)/m
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨g,w,⟨hw,?_,?_⟩,?_⟩
  · intro j
    have hh := hc j
    unfold avg at *
    simp only [g,mul_div_assoc',← sum_div,hh]
    field_simp
  · intro j i l
    unfold g
    rw [← sub_div,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hd j i l) hp.le
  · intro i
    refine ⟨⟨fun j => by unfold g; positivity,?_⟩, fun j => ⟨r i j,rfl⟩⟩
    unfold g
    rw [← sum_div,ht,div_self hp.ne']

lemma tile_lower {m : ℕ} (hm : 0 < m) {k : Param} (u : Fin 3 → ℕ)
    (h0 : (∑ i, (u i:ℝ))+1 = m) {w : Param} (hw : Law w)
    (hc : ∀ i, w i = (m:ℝ)*k i-u i) : Cell m k := by
  refine tile_from hm hw (fun i j => u j+if i=j then 1 else 0) ?_ ?_ ?_
  · intro i
    simpa [sum_add_distrib] using h0
  · intro j
    simp only [avg,Nat.cast_add,mul_add,sum_add_distrib,← sum_mul,hw.sum]
    simp [hc]
  · intro j i l
    by_cases hi : i=j <;> by_cases hl : l=j <;> simp [hi,hl]

lemma tile_upper {m : ℕ} (hm : 0 < m) {k : Param} (u : Fin 3 → ℕ)
    (h0 : (∑ i, (u i:ℝ))+2 = m) {w : Param} (hw : Law w)
    (hc : ∀ i, w i = 1-((m:ℝ)*k i-u i)) : Cell m k := by
  refine tile_from hm hw (fun i j => u j+if i=j then 0 else 1) ?_ ?_ ?_
  · intro i
    have ht : (∑ j : Fin 3, (if i=j then 0 else 1:ℝ))=2 := by
      have hv (j : Fin 3) : (if i=j then 0 else 1:ℝ) = 1 - if i=j then 1 else 0 := by
        split <;> norm_num
      simp only [hv,sum_sub_distrib]
      norm_num
    simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_add_distrib,ht,h0]
  · intro j
    have hel (i : Fin 3) : ((if i=j then 0 else 1:ℕ):ℝ) = 1 - if i=j then 1 else 0 := by
      split <;> norm_num
    simp only [avg,Nat.cast_add,hel,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      ← sum_mul,hw.sum]
    simp [hc]
  · intro j i l
    by_cases hi : i=j <;> by_cases hl : l=j <;> simp [hi,hl]
