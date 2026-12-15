import DiagonalOverlap.Offset
import DiagonalOverlap.History

/-! One absolute time axis for unequal bands of selected windows. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {I A ι : Type*} [Fintype I] [Fintype A]
  [Fintype ι] {m n : ι → ℕ} (t : I → ℕ) (a : ι → ℕ)

def ordered (m n : ι → ℕ) (a : ι → ℕ) : Prop :=
  ∀ i k, i ≠ k → ends (a i) (m i) (n i) ≤ a k ∨ ends (a k) (m k) (n k) ≤ a i

def separated (u : Finset (Item m n)) : Prop :=
  ∀ j ∈ u, ∀ l ∈ u, j ≠ l →
    Disjoint (slot t (a j.1) j.2) (slot t (a l.1) l.2)

theorem separated_tests (gap : ordered m n a) (s : Schedule m n) :
    separated t a (tests m n s) := by
  rintro ⟨i,j⟩ hj ⟨k,l⟩ hl hne
  by_cases h : i = k
  · subst k
    exact slot_sample t (a i) j l (s i) (fun e => hne (by rw [e]))
      (mem_filter.mp hj).2 (mem_filter.mp hl).2
  · rcases gap i k h with h1|h2
    · exact across t (a i) h1 j l
    · exact (across t (a k) h2 l j).symm

variable [DecidableEq I] [DecidableEq ι] [Nonempty ι] [∀ i, NeZero (n i)]

theorem absolute_packet (μ : I → Law A)
    (Z : ∀ i, Candidate (m i) (n i) → (I → A) → ℝ)
    (v : Trial m n I A → Item m n → ℝ)
    {d c C r : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r)
    (hz : ∀ i j w, 0 ≤ Z i j w) (hu : ∀ i j w, Z i j w ≤ d)
    (past : ∀ i j w z, (∀ k, t k < a i + age j + n i → w k = z k) → Z i j w = Z i j z)
    (lower : ∀ i w, c * n i / 2 ≤ pathTotal μ (slot t (a i)) (Z i) w)
    (upper : ∀ i w, pathTotal μ (slot t (a i)) (Z i) w ≤ C * n i)
    (enough : 1 ≤ r * (Fintype.card ι * (c/4) / 2))
    (cap : ∀ x j, j ∈ tests m n x.1 → v x j ≤ 1)
    (compare : ∀ x i j, takeAge j (x.1 i) ≠ 0 → r * Z i j x.2 ≤ v x ⟨i,j⟩) :
    (c/4)^2/(4*(d*C/2 + 2*C^2)) ≤ (trials m n μ).mass (success v (fun x => tests m n x.1)) := by
  have hm (i : ι) := slot_bounds t (a i) μ (Z i) d c C hd hC.le (hz i) (hu i)
    (past i) (lower i) (upper i)
  refine packet_probability (c := c/4) (C := d*C/2 + 2*C^2) (r := r)
    (trials m n μ) (scores m n Z) v (fun x => tests m n x.1)
    (by positivity : 0 ≤ c/4) (by positivity : 0 < d*C/2 + 2*C^2) hr ?_ ?_ enough cap (trace_lower Z v r compare)
  · intro i
    exact (hm i).1.trans_eq (trial_test Z μ id i).symm
  · intro i
    rw [trial_test Z μ (· ^ 2) i]
    exact (hm i).2

end DiagonalOverlap
