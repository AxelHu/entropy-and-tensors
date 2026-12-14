import CommutingGraph.Core
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Multiplicative notation for characters of the small derived group. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable {V : Type*} [DecidableEq V]

abbrev Tone (D : Subgroup H) := AddChar (Additive D) ℂ

variable {D K : Subgroup H} {x y : H}

def note (χ : Tone D) (x : H) := if h : x ∈ D then χ (Additive.ofMul ⟨x,h⟩) else 0

@[simp] lemma note_one (χ : Tone D) : note χ 1 = 1 := by
  rw [note,dif_pos (one_mem D)]
  exact χ.map_zero_eq_one

lemma note_mul (χ : Tone D) (hx : x ∈ D) (hy : y ∈ D) :
    note χ (x*y) = note χ x * note χ y := by
  rw [note,dif_pos (D.mul_mem hx hy),note,dif_pos hx,note,dif_pos hy]
  exact χ.map_add_eq_mul (Additive.ofMul ⟨x,hx⟩) (Additive.ofMul ⟨y,hy⟩)

def silent (χ : Tone D) : Subgroup H where
  carrier := {x | x ∈ D ∧ note χ x = 1}
  one_mem' := ⟨one_mem _,note_one _⟩
  mul_mem' hx hy := ⟨D.mul_mem hx.1 hy.1,by rw [note_mul χ hx.1 hy.1,hx.2,hy.2,one_mul]⟩
  inv_mem' hx := by
    refine ⟨D.inv_mem hx.1,?_⟩
    simpa only [inv_mul_cancel,note_one,hx.2,mul_one] using
      (note_mul χ (D.inv_mem hx.1) hx.1).symm

lemma silent_iff (χ : Tone D) (hx : x ∈ D) : x ∈ silent χ ↔ note χ x = 1 :=
  ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩

lemma derived_comm (h : Two K) : IsMulCommutative ↥⁅K,K⁆ :=
  ⟨⟨fun a b => Subtype.ext (two_comm h b.2 (commutator_le_self _ a.2))⟩⟩

variable [Fintype H]

lemma sum_rotate (A : Subgroup H) (f : H → ℂ) (hx : x ∈ A) :
    ∑ y ∈ cells A, f (x*y) = ∑ y ∈ cells A, f y := by
  exact Finset.sum_bij' (fun y _ => x*y) (fun y _ => x⁻¹*y)
    (fun _ h => cells_mem.mpr (A.mul_mem hx (cells_mem.mp h)))
    (fun _ h => cells_mem.mpr (A.mul_mem (A.inv_mem hx) (cells_mem.mp h)))
    (by intros;simp) (by intros;simp) (fun _ _ => rfl)

lemma sum_drops (A : Subgroup H) (f : H → ℂ) (hx : x ∈ A) (hn : f x ≠ 1)
    (h : ∀ y ∈ A, f (x*y) = f x * f y) : ∑ y ∈ cells A, f y = 0 := by
  have he : f x * ∑ y ∈ cells A, f y = 1 * ∑ y ∈ cells A, f y := by
    rw [one_mul,Finset.mul_sum,←sum_rotate A f hx]
    exact Finset.sum_congr rfl fun y hy => (h y (cells_mem.mp hy)).symm
  exact of_not_not fun hh => hn (mul_right_cancel₀ hh he)

lemma note_mean [IsMulCommutative D] (hx : x ∈ D) :
    (𝔼 χ : Tone D, note χ x) = if x = 1 then (1:ℂ) else 0 := by
  simp only [note,dif_pos hx]
  rw [AddChar.expect_apply_eq_ite]
  have he : Additive.ofMul (⟨x,hx⟩ : D) = 0 ↔ x = 1 :=
    ⟨fun h => congrArg Subtype.val (congrArg Additive.toMul h),fun e => by subst x;rfl⟩
  simp only [he]

end CommutingGraph
