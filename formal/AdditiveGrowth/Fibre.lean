import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact fibre accounting for a finite observation, using natural logarithms. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {Ω V : Type*}

def fibre (S : Finset Ω) (g : Ω → V) (v : V) : Finset Ω := S.filter (fun x => g x = v)

def missed (S C : Finset Ω) (g : Ω → V) : Finset Ω :=
  S.filter fun x => g x ∉ C.image g

def count (S : Finset Ω) (g : Ω → V) (v : V) : ℝ := #(fibre S g v)

def cost (S : Finset Ω) (g : Ω → V) (x : Ω) : ℝ := Real.log ((#S : ℝ) / count S g (g x))

def score (S : Finset Ω) (g : Ω → V) : ℝ := ∑ x ∈ S, cost S g x

lemma pos_count {S : Finset Ω} {g : Ω → V} {v : V} (h : v ∈ S.image g) :
    0 < count S g v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  have h' : 0 < #(fibre S g (g x)) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  unfold count; exact_mod_cast h'

lemma rec_weight (S : Finset Ω) (g : Ω → V) (w : V → ℝ) :
    (∑ x ∈ S, w (g x) / count S g (g x)) = ∑ v ∈ S.image g, w v := by
  rw [← sum_fiberwise_of_maps_to (g := g) (t := S.image g) (fun _ h => mem_image_of_mem g h)]
  refine sum_congr rfl fun v hv => ?_
  have hp := pos_count hv
  calc
    _ = ∑ _ ∈ fibre S g v, w v / count S g v := by
      exact sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2]
    _ = w v := by
      rw [sum_const, nsmul_eq_mul]
      change count S g v * (w v / count S g v) = _
      field_simp

lemma sum_seen (S C : Finset Ω) (g : Ω → V) :
    (∑ x ∈ C, count S g (g x) / count C g (g x)) +
      (#(missed S C g) : ℝ) = #S := by
  rw [rec_weight C g (count S g)]
  have h : ∑ v ∈ C.image g, count S g v =
      ∑ x ∈ S, if g x ∈ C.image g then (1:ℝ) else 0 := by
    simp only [count, fibre, show ∀ A : Finset Ω, (#A : ℝ) = ∑ _ ∈ A, (1:ℝ) by simp]
    simp only [sum_filter]
    rw [sum_comm]
    simp
  rw [h]
  have hm : (#(missed S C g) : ℝ) =
      ∑ x ∈ S, if g x ∉ C.image g then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp [missed]
  rw [hm, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := sum_congr rfl fun x _ => by
      by_cases hx : g x ∈ C.image g <;> simp only [hx,not_true_eq_false, ↓reduceIte, not_false_eq_true, zero_add, add_zero]
    _ = _ := by simp

end AdditiveGrowth
