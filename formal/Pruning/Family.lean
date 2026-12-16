import Pruning.Flatten
import Pruning.Width

/-! A family of simultaneous restrictions. A later capacity may use all preceding restrictions. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

variable {I X J : Type} [Fintype I] [Fintype X] [DecidableEq I]

theorem adapt {U : List J} {T : J → Plan X I} {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    (h : ∀ l j r, U = l ++ j::r →
      ∀ ν, Good μ ν → (∀ i ∈ l, profile (T i).new (T i).read ν) →
        profile (T j).old (T j).read ν) :
    Allowed (U.map T) μ := by
  induction U generalizing μ with
  | nil => trivial
  | cons i tail ih =>
    rw [List.map_cons,Allowed]
    constructor
    · apply (profile_iff hp _).mp
      exact h [] i tail rfl μ (fun x => ⟨hp x,id⟩)
        (fun _ hj => False.elim (List.not_mem_nil hj))
    intro ν hn hw
    apply ih (fun x => (hn x).1)
    intro l j r e ξ hz hP
    apply h (i::l) j r (by simp [e]) ξ (hn.trans hz)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact (profile_iff (fun x => (hz x).1) _).mpr
        (width_mono hw (fun x => (hn x).1) hz)
    exact hP u hu

theorem family (U : List J) (D : J → List (X → I)) (b k : J → ℕ) (a : J → ℝ)
    (hA : ∀ j, 0 < a j ∧ a j < 1) (hc : ∀ j, (b j : ℝ)^(a j) ≤ k j)
    (μ : X → ℝ) (hp : ∀ x, 0 ≤ μ x)
    (h : ∀ l j r, U = l ++ j::r → ∀ ν, Good μ ν →
      (∀ i ∈ l, profile (k i) (D i) ν) → profile (b j) (D j) ν) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (v : Ω → X → ℝ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, Good μ (v i) ∧ ∀ j ∈ U, profile (k j) (D j) (v i)) ∧
      (∀ x, ∑ i, p i * v i x = μ x) ∧
      (∀ x s, (U.map a).prod * ∑ i, p i * (v i x * mass (v i) s)
        ≤ μ x * (mass μ univ ^ (1 - (U.map a).prod) * mass μ s ^ (U.map a).prod)) := by
  let T : J → Plan X I := fun j => ⟨D j, b j, k j, a j, (hA j).1, (hA j).2, hc j⟩
  obtain ⟨L,hL,wL⟩ := cascade hp (U.map T) (adapt hp h)
  obtain ⟨Ω,iΩ,p,v,h0,h1,h2,h3⟩ := Mix.flatten (Mix.join hL.good wL)
  refine ⟨Ω,iΩ,p,v,h0,h1,?_,?_,?_⟩
  · intro i
    refine ⟨(h2 i).1,?_⟩
    intro j hj
    apply (profile_iff (fun x => ((h2 i).1 x).1) _).mpr
    exact (h2 i).2 (T j) (List.mem_map_of_mem hj)
  · intro x
    rw [← h3 (fun ν => ν x)]
    exact hL.mean x
  · intro x s
    have he : rate (U.map T) = (U.map a).prod := by
      rw [rate,List.map_map];rfl
    rw [← h3 (fun ν => ν x * mass ν s), ← he]
    exact hL.pair x s

end Pruning
