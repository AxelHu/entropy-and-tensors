import DiagonalOverlap.Window

/-! Chronological locations of blocks: no truncation of times before the band. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {I A : Type*} [Fintype I] [Fintype A] {m n : ℕ} (t : I → ℕ) (a : ℕ)

/-- The candidate of relative age i inspects precisely the times
a + i, ..., a + i + n - 1. Times strictly before a are still
available as intervening history, not part of the first test block. -/
def slot (j : Candidate m n) := univ.filter fun k =>
  a + age j ≤ t k ∧ t k < a + age j + n

lemma slot_mem {j : Candidate m n} {k : I} :
    k ∈ slot t a j ↔ a + age j ≤ t k ∧ t k < a + age j + n := by
  simp [slot]

lemma slot_order {i j : Candidate m n} (h : later i j) :
    Disjoint (slot t a i) (slot t a j) := by
  refine disjoint_left.mpr (fun k hi hj => ?_)
  have hi' := (slot_mem t a |>.mp hi).2
  have hj' := (slot_mem t a |>.mp hj).1
  unfold later at h
  omega

theorem slot_sample (i j : Candidate m n) (s : Choice m n) (h : i ≠ j)
    (hi : takeAge i s ≠ 0) (hj : takeAge j s ≠ 0) :
    Disjoint (slot t a i) (slot t a j) := by
  rcases disjoint_choices i j s h hi hj with e|e
  · exact slot_order t a e
  · exact (slot_order t a e).symm

theorem slot_bounds [DecidableEq I] [NeZero n] (μ : I → Law A)
    (Z : Candidate m n → (I → A) → ℝ)
    (d c C : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hz : ∀ j w, 0 ≤ Z j w) (hu : ∀ j w, Z j w ≤ d)
    (past : ∀ j w z, (∀ k, t k < a + age j + n → w k = z k) → Z j w = Z j z)
    (lower : ∀ w, c * n / 2 ≤ pathTotal μ (slot t a) Z w)
    (upper : ∀ w, pathTotal μ (slot t a) Z w ≤ C * n) :
    c/4 ≤ mean (bandLaw m n (joint μ)) (band Z) ∧
    mean (bandLaw m n (joint μ)) (fun x => (band Z x)^2) ≤ d*C/2 + 2*C^2 := by
  refine band_moments μ (slot t a) Z d c C hd hc hz hu ?_ lower upper
  intro i j h w z
  refine past i _ _ (fun k hk => ?_)
  have hn : k ∉ slot t a j := by
    intro e
    have he := ((slot_mem t a).mp e).1
    unfold later at h
    omega
  simp [refresh, hn]

lemma age_lt (i : Candidate m n) : age i < n * m := by
  unfold age
  have h := Nat.mul_le_mul_left n (show i.1.val + 1 ≤ m from i.1.isLt)
  rw [Nat.mul_succ] at h
  omega

def ends (a m n : ℕ) := a + n*m + n

theorem across {b k l : ℕ} (h : ends a m n ≤ b)
    (i : Candidate m n) (j : Candidate k l) :
    Disjoint (slot t a i) (slot t b j) := by
  refine disjoint_left.mpr (fun u hi hj => ?_)
  have hi' := ((slot_mem t a).mp hi).2
  have hj' := ((slot_mem t b).mp hj).1
  have e := age_lt i
  unfold ends at h
  omega

end DiagonalOverlap
