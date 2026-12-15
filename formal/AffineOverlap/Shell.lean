import AffineOverlap.BallBudget

/-! Mass separation for close pairs in a growing path of pseudometrics. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω : Type*} [Fintype Ω] {μ : Law Ω}

structure Path (Ω : Type*) where
  d : ℕ → Ω → Ω → ℝ
  nn : ∀ j x y, 0 ≤ d j x y
  diag : ∀ j x, d j x x = 0
  symm : ∀ j x y, d j x y = d j y x
  tri : ∀ j x y z, d j x z ≤ d j x y + d j y z
  grow : ∀ j x y, 2*d j x y ≤ d (j+1) x y

namespace Path
variable (D : Path Ω)

omit [Fintype Ω] in
lemma grows (j h : ℕ) (x y : Ω) :
    2^h * D.d j x y ≤ D.d (j+h) x y := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (D.grow (j+h) x y)

def ball (r : ℝ) (j : ℕ) (x : Ω) : Finset Ω := univ.filter fun y => D.d j x y ≤ r

@[simp] lemma mem_ball {j : ℕ} {x y : Ω} {r : ℝ} : y ∈ D.ball r j x ↔ D.d j x y ≤ r := by
  simp [ball]

lemma center {r : ℝ} (hr : 0 ≤ r) (j : ℕ) (x : Ω) : x ∈ D.ball r j x :=
  (D.mem_ball).mpr (by rw [D.diag]; exact hr)

lemma lift_ball {r R : ℝ} {h : ℕ} (ha : R ≤ 2^h * r) (j : ℕ) (x : Ω) :
    D.ball R (j+h) x ⊆ D.ball r j x := by
  intro y hy
  exact D.mem_ball.mpr (le_of_mul_le_mul_left
    ((D.grows j h x y).trans ((D.mem_ball.mp hy).trans ha)) (by positivity))

lemma stretch {r R : ℝ} (ha : r ≤ R) (j : ℕ) (x : Ω) :
    D.ball r j x ⊆ D.ball R j x :=
  fun _ hy => D.mem_ball.mpr ((D.mem_ball.mp hy).trans ha)

lemma pair_ball {r : ℝ} {j : ℕ} {x y : Ω} (hr : r ≤ 1) (h : D.d j x y ≤ 1) :
    D.ball r j x ∪ D.ball r j y ⊆ D.ball 2 j x := by
  intro a ha
  rcases mem_union.mp ha with hx|hy
  · apply D.mem_ball.mpr
    linarith [D.mem_ball.mp hx]
  · apply D.mem_ball.mpr
    linarith [D.tri j x y a,D.mem_ball.mp hy]

lemma separate {r : ℝ} {j : ℕ} {x y : Ω} (h : 2*r < D.d j x y) :
    Disjoint (D.ball r j x) (D.ball r j y) := by
  rw [Finset.disjoint_left]
  intro a hx hy
  have hy' := D.mem_ball.mp hy
  rw [D.symm j y a] at hy'
  linarith [D.tri j x a y,D.mem_ball.mp hx]

end Path

lemma gap_large (μ : Law Ω) {S L : Finset Ω} (hp : 0 < μ.mass S)
    (h : 2*μ.mass S ≤ μ.mass L) :
    Real.log 2 ≤ logGap μ S L := by
  have hi := Real.log_le_log (mul_pos two_pos hp) h
  rw [Real.log_mul two_pos.ne' hp.ne'] at hi
  unfold logGap
  linarith

variable (μ) (D : Path Ω)

def loss (r : ℝ) (j : ℕ) (x : Ω) := logGap μ (D.ball r j x) (D.ball 2 j x)

def hit (r z : ℝ) : ℝ := if r < z then 1 else 0

lemma pair_gap {r : ℝ} (hp : 0 < r) (hr : r ≤ 1)
    {j : ℕ} {x y : Ω} (hx : 0 < μ.p x) (hy : 0 < μ.p y) (hc : D.d j x y ≤ 1) :
    Real.log 2 * hit (2*r) (D.d j x y) ≤ loss μ D r j x + loss μ D r j y := by
  have hs t : 0 < μ.p t → 0 < μ.mass (D.ball r j t) :=
    fun h => h.trans_le (atom_le μ (D.center hp.le j t))
  have hn t (h : 0 < μ.p t) : 0 ≤ loss μ D r j t :=
    gap_nn μ (hs t h) (D.stretch (by linarith) j t)
  unfold hit
  split
  next h =>
    rw [mul_one]
    have ha := mass_mono μ (D.pair_ball hr hc)
    have hb := mass_mono μ (D.pair_ball hr (by rw [D.symm]; exact hc : D.d j y x ≤ 1))
    rw [mass,sum_union (D.separate h)] at ha
    rw [union_comm,mass,sum_union (D.separate h)] at hb
    rcases le_total (μ.mass (D.ball r j x)) (μ.mass (D.ball r j y)) with hxy | hyx
    · exact le_add_of_le_of_nonneg (gap_large μ (hs x hx)
        (by unfold mass at *; linarith)) (hn y hy)
    · exact le_add_of_nonneg_of_le (hn x hx) (gap_large μ (hs y hy)
        (by unfold mass at *; linarith))
  next => rw [mul_zero]; exact add_nonneg (hn x hx) (hn y hy)

end AffineOverlap
