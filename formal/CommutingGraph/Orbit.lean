import CommutingGraph.Lifts
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.GCongr

/-! A commutator row is uniformly distributed over its image, even when
we average over a subgroup not containing the fixed endpoint. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

def cells (A : Subgroup H) := Finset.univ.filter fun x => x ∈ A

@[simp] lemma cells_mem {A : Subgroup H} {x : H} : x ∈ cells A ↔ x ∈ A := by simp [cells]

lemma cells_card (A : Subgroup H) : (cells A).card = Nat.card A := by
  rw [Nat.card_eq_fintype_card];exact (Fintype.card_subtype _).symm

lemma cells_mono {A B : Subgroup H} (h : A ≤ B) : cells A ⊆ cells B :=
  fun _ hx => cells_mem.mpr (h (cells_mem.mp hx))

@[simp] lemma cells_top : cells (⊤ : Subgroup H) = Finset.univ := by ext; simp

def size (A : Subgroup H) : ℝ := (cells A).card

lemma size_pos (A : Subgroup H) : 0 < size A := by
  rw [size,cells_card,Nat.cast_pos];exact Nat.card_pos

def rowSet (A : Subgroup H) (x : H) :=
  (cells A).image fun y => ⁅x,y⁆

def fixedRow (A : Subgroup H) (x : H) :=
  (cells A).filter fun y => ⁅x,y⁆ = 1

lemma fixed_one (A : Subgroup H) (x : H) : 1 ∈ fixedRow A x := by
  simp [fixedRow,commutatorElement_def]

lemma row_one (A : Subgroup H) (x : H) : 1 ∈ rowSet A x :=
  Finset.mem_image.mpr ⟨1,cells_mem.mpr (one_mem A),by simp [commutatorElement_def]⟩

lemma row_mono {A B : Subgroup H} (h : A ≤ B) (x : H) :
    rowSet A x ⊆ rowSet B x := Finset.image_mono (fun y => ⁅x,y⁆) (cells_mono h)

omit [Fintype H] in
lemma comm_eq (x a b : H) : ⁅x,b⁆ = ⁅x,a⁆ ↔ ⁅x,a⁻¹*b⁆ = 1 := by
  have he : ⁅x,a⁻¹*b⁆ = a⁻¹ * (⁅x,a⁆⁻¹ * ⁅x,b⁆) * a := by
    simp only [commutatorElement_def];group
  rw [he]
  constructor
  · intro h;rw [h];group
  · intro h
    have : ⁅x,a⁆⁻¹ * ⁅x,b⁆ = 1 := by
      calc
        _ = a * (a⁻¹ * (⁅x,a⁆⁻¹ * ⁅x,b⁆) * a) * a⁻¹ := by group
        _ = 1 := by rw [h];group
    exact (inv_mul_eq_one.mp this).symm

lemma fiber_card (A : Subgroup H) (x z : H) (hz : z ∈ rowSet A x) :
    ((cells A).filter fun y => ⁅x,y⁆ = z).card = (fixedRow A x).card := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  rw [cells_mem] at ha
  refine Finset.card_bij' (fun y _ => a⁻¹*y) (fun y _ => a*y) ?_ ?_
    (by intros;simp) (by intros;simp)
  · intro y hy
    rw [Finset.mem_filter,cells_mem,comm_eq] at hy
    exact Finset.mem_filter.mpr ⟨cells_mem.mpr (A.mul_mem (A.inv_mem ha) hy.1),hy.2⟩
  · intro y hy
    rw [fixedRow,Finset.mem_filter,cells_mem] at hy
    rw [Finset.mem_filter,cells_mem,comm_eq,inv_mul_cancel_left]
    exact ⟨A.mul_mem ha hy.1,hy.2⟩

lemma push_row (A : Subgroup H) (x : H) (f : H → ℝ) :
    ∑ y ∈ cells A, f ⁅x,y⁆ = (fixedRow A x).card * ∑ z ∈ rowSet A x, f z := by
  have hf : ∀ y ∈ cells A, ⁅x,y⁆ ∈ rowSet A x :=
    fun y hy => Finset.mem_image.mpr ⟨y,hy,rfl⟩
  rw [←Finset.sum_fiberwise_of_maps_to (g:=fun y => ⁅x,y⁆) hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [← fiber_card A x z hz,←nsmul_eq_mul,←Finset.sum_const]
  exact Finset.sum_congr rfl fun y hy => congrArg f (Finset.mem_filter.mp hy).2

lemma row_size (A : Subgroup H) (x : H) :
    size A = (fixedRow A x).card * ((rowSet A x).card:ℝ) := by
  simpa only [size,Finset.sum_const,nsmul_eq_mul,mul_one] using push_row A x (fun _ => 1)

end CommutingGraph
