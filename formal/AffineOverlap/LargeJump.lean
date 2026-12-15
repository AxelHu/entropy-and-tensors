import AffineOverlap.TailBudget

/-! A simultaneous first-moment estimate for large, possibly irregular, jumps. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

def oneStep (d : Ω → Ω → ℝ) (h : ℕ) :=
  ∑ x, μ.p x * logGap μ (univ.filter fun y => d x y ≤ q h)
    (univ.filter fun y => d x y ≤ 2)

def overhead (d : Ω → Ω → ℝ) (k m : ℕ) :=
  ∑ l ∈ range m, q l * oneStep μ d (k+l)

lemma oneStep_bound (D : Path Ω) (n h : ℕ) :
    ∑ j ∈ range n, oneStep μ (D.d j) h ≤ ((h:ℝ)+1) * μ.H id := by
  have hh : 2 ≤ (2:ℝ)^(h+1) * q h := by rw [pow_succ',mul_assoc,q_inv,mul_one]
  have hb := ball_budget μ (D.ball (q h)) (D.ball 2) n (h+1)
    (D.center (q_pos _).le) (D.stretch ((q_one _).trans one_le_two)) (D.lift_ball hh)
  rw [Nat.cast_add,Nat.cast_one] at hb
  exact hb

lemma overhead_bound (D : Path Ω) (n k m : ℕ) :
    ∑ j ∈ range n, overhead μ (D.d j) k m ≤
      (8*((k:ℝ)+1)) * μ.H id := by
  unfold overhead
  rw [sum_comm]
  have hs : (∑ l ∈ range m, q l * ((k+l:ℕ)+1:ℝ)) ≤ 8*((k:ℝ)+1) := by
    have h' := bin_budget 0 m
    simp only [budget,q,pow_zero,Nat.cast_zero,mul_zero,zero_add,mul_one] at h'
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (k:ℝ)+1))
    rw [sum_mul]
    refine sum_le_sum fun l _ => ?_
    rw [mul_assoc,Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ (q_pos l).le
    nlinarith [Nat.cast_nonneg (α := ℝ) l,Nat.cast_nonneg (α := ℝ) k]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (entropy_nn μ))
  rw [sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (oneStep_bound μ D n (k+l)) (q_pos _).le

variable {Γ : Type*} [Fintype Γ] (ν : Law Γ) (D : Γ → Path Ω) (K : ℕ → Γ → ℕ)

/-- Each jump only has to be independent of its own current pseudometric. -/
def free (p : ℕ → ℝ) := ∀ j k (f : (Ω → Ω → ℝ) → ℝ),
    ∑ g, ν.p g * (if K j g = k then f ((D g).d j) else 0) =
      p k * ∑ g, ν.p g * f ((D g).d j)

theorem large_jumps (p : ℕ → ℝ) (hn : ∀ k, 0 ≤ p k)
    (hf : free ν D K p) (S : Finset ℕ) (n m : ℕ) :
    (∑ j ∈ range n, ∑ g, ν.p g * (if K j g ∈ S then
        overhead μ ((D g).d j) (K j g) m else 0)) ≤
      8 * (∑ k ∈ S, p k * ((k:ℝ)+1)) * μ.H id := by
  have hp j g : (if K j g ∈ S then overhead μ ((D g).d j) (K j g) m else 0) =
      ∑ k ∈ S, if K j g = k then overhead μ ((D g).d j) k m else 0 := by simp
  simp_rw [hp,mul_sum]
  have hj j : (∑ g, ∑ k ∈ S, ν.p g * (if K j g = k then
      overhead μ ((D g).d j) k m else 0)) =
      ∑ k ∈ S, p k * ∑ g, ν.p g * overhead μ ((D g).d j) k m := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => hf j k (fun d => overhead μ d k m)
  simp_rw [hj]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [←mul_sum,sum_comm]
  have hh : (∑ g, ∑ j ∈ range n, ν.p g * overhead μ ((D g).d j) k m) ≤
      (8*((k:ℝ)+1)) * μ.H id := by
    simpa only [←mul_sum,←sum_mul,ν.total,one_mul] using
      sum_le_sum (s:=univ) fun g _ => mul_le_mul_of_nonneg_left
        (overhead_bound μ (D g) n k m) (ν.nn g)
  exact (mul_le_mul_of_nonneg_left hh (hn k)).trans_eq (by ring)

end AffineOverlap
