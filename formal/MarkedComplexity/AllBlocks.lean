import MarkedComplexity.Extension
import MarkedComplexity.Tensor
import Mathlib.Topology.Instances.AddCircle.Real

/-! The all-block strengthening also fails: circle-valued identities
cannot distinguish the target's extra divisibility from the source. -/
namespace MarkedComplexity.Deduction
open Finset

def mulBit (x : Word 2) := x 0 * x 1

set_option maxHeartbeats 4000000 in
lemma box_moment : ∀ x y : Bits, ∑ j : Corners, vertex j x * vertex j y = 0 := by
  decide +kernel

def mixed (g : Word 2 → F) := g ![1,1] - g ![1,0] - g ![0,1] + g ![0,0]

lemma mixed_eq (g : Word 2 → F) (x y : F) :
    g ![x,y] - g ![x,0] - g ![0,y] + g ![0,0] = mixed g * (x*y) := by
  rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;>
    simp only [mixed, mul_zero,mul_one] <;> abel

lemma impossible (g : J → Word 2 → F) (k : F)
    (h : ∀ x y : V, read mark x * read mark y +
      ∑ j, g j ![read (row j) x, read (row j) y] = k) : False := by
  have he (x y : V) : read mark x * read mark y +
       ∑ j, mixed (g j) * (read (row j) x * read (row j) y) = 0 := by
    simp_rw [← mixed_eq, sum_add_distrib, sum_sub_distrib]
    have hz : ∀ v, read v 0 = 0 := by simp [read]
    have hx := h x 0
    have hy := h 0 y
    have h00 := h 0 0
    simp only [hz, zero_mul,mul_zero,zero_add] at hx hy h00
    rw [hx,hy,h00,← h x y]
    abel
  refine square_free (fun j ↦ -mixed (g j)) ?_
  intro a b
  have ea (i : Fin 6) (r : V) : read r (Pi.single i 1) = r i := by
    rw [read_eq,sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji,mul_zero]
    · simp
  have e := he (Pi.single a 1) (Pi.single b 1)
  simp only [ea] at e
  simp only [neg_mul,sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left e

lemma no_complete (g : Test system 2 F) (hg : Exact system g) (hf : g none = mulBit) :
    False := by
  let k := ∑ j : Option J, g j (system.r j ∘ fun _ ↦ (0 : V))
  have e (a : Data 2) : mulBit (project mark a) + (∑ j, g (some j) (project (row j) a)) = k := by
    have he := hg a (fun _ ↦ (0 : V))
    change (∑ j : Option J, g j (system.r j ∘ a)) = k at he
    rw [Fintype.sum_option,hf] at he
    exact he
  refine impossible (fun j ↦ g (some j)) k ?_
  intro x y
  have ea : ∀ v : V, project v ![x,y] = ![read v x, read v y] := by
    intro v
    ext i
    fin_cases i <;> rfl
  have eq := e ![x,y]
  simp_rw [ea] at eq
  exact eq

lemma mul_input : Exact box (n := 2) (A := F) (fun _ ↦ mulBit) := by
  intro x y
  have ht (z : Fin 2 → Bits) : ∑ c : Corners, mulBit (vertex c ∘ z) = 0 :=
    box_moment (z 0) (z 1)
  exact (ht x).trans (ht y).symm

theorem fails_two : ¬Sound marked 2 F := by
  intro h
  obtain ⟨g,hg,hm⟩ := h _ mul_input
  have hf : g none = mulBit := funext (matched (hm none far false ⟨rfl,rfl,rfl⟩))
  exact no_complete g hg hf

theorem halves_circle : Halves (AddCircle (1 : ℝ)) := by
  intro a
  induction a using Quotient.inductionOn with
  | h t =>
    refine ⟨↑(t/2),?_⟩
    rw [← AddCircle.coe_add,add_halves]

theorem all_blocks :
    (∀ n : ℕ, Sound marked n (AddCircle (1 : ℝ))) ∧ ¬Proves marked :=
  ⟨transfer halves_circle,fun h ↦ fails_two (sound h _ _)⟩

end MarkedComplexity.Deduction
