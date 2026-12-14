import SpectralFlags.Flags

/-! The sharp scheduling calculation in exponent at most p², clearing denominators.
The carry e i is the cumulative surplus just before layer i. -/
namespace SpectralFlags
open Finset

/-- Weights p^(n-1), ..., p, 1. -/
def series (p : ℤ) (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => p * series p x n + x n

def front (m d : ℕ) (i : ℕ) : ℤ :=
  (min d ((i+1)*m) : ℕ) - (min d (i*m) : ℕ)

lemma total_front (m d n : ℕ) : ∑ i ∈ range n, front m d i =
    (min d (n*m):ℕ) := by
  have e := sum_range_sub (fun i => ((min d (i*m):ℕ):ℤ)) n
  simpa [front] using e

lemma front_bounds (m d i : ℕ) : 0 ≤ front m d i ∧ front m d i ≤ m := by
  unfold front
  rw [Nat.succ_mul]
  omega

lemma dominates {p : ℤ} (hp : 1 ≤ p) {x y : ℕ → ℤ} {n : ℕ}
    (h : ∀ k ≤ n, ∑ i ∈ range k, x i ≤ ∑ i ∈ range k, y i) :
    series p x n + ((∑ i ∈ range n, y i) - ∑ i ∈ range n, x i) ≤ series p y n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have ih := ih fun k hk => h k (by omega)
    have e := mul_le_mul_of_nonneg_left ih (show 0 ≤ p by omega)
    have f := le_mul_of_one_le_left (sub_nonneg.mpr (h n (by omega))) hp
    rw [mul_add] at e
    rw [sum_range_succ,sum_range_succ,series,series]
    linarith only [e,f]

lemma maximize {p : ℤ} (hp : 1 ≤ p) {d m n : ℕ} {q : ℕ → ℤ}
    (h : ∀ k ≤ n, ∑ i ∈ range k, q i ≤ d) :
    series p (fun i => min (q i) m) n ≤ series p (front m d) n := by
  have e (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range k, min (q i) (m:ℤ) ≤ ∑ i ∈ range k, front m d i := by
    rw [total_front]
    have a := (sum_le_sum (s:=range k) (fun i _ => min_le_left (q i) (m:ℤ))).trans (h k hk)
    have b := sum_le_sum (s:=range k) (fun i _ => min_le_right (q i) (m:ℤ))
    simpa only [Nat.cast_min,Nat.cast_mul] using le_min a
      (show ∑ i ∈ range k, min (q i) (m:ℤ) ≤ k * (m:ℤ) by
        simpa [nsmul_eq_mul] using b)
  exact (le_add_of_nonneg_right (sub_nonneg.mpr (e n le_rfl))).trans (dominates hp e)

def gain (p : ℤ) (q k b : ℕ → ℤ) (i : ℕ) : ℤ :=
  (p-1)*(k i-b i) + (p-1)^2*q i

lemma amortize {p : ℤ} (hp : 1 ≤ p) {m n : ℕ} {q k b e : ℕ → ℤ}
    (hk : ∀ i < n, 2*q i ≤ k i)
    (hb : ∀ i < n, b i ≤ 2*(m:ℤ)+1)
    (balance : ∀ i < n, e (i+1) + k i = e i + b i)
    (live : ∀ i ≤ n, 0 ≤ e i) :
    series p (gain p q k b) n + (p-1)*e n ≤
      (p-1)^2 * series p (fun i => min (q i) m) n + (p-1) * p^n * e 0 := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (ih (fun i hi => hk i (by omega))
      (fun i hi => hb i (by omega)) (fun i hi => balance i (by omega))
      (fun i hi => live i (by omega))) (show 0 ≤ p by omega)
    have en := balance n (by omega)
    have qn := hk n (by omega)
    have bn := hb n (by omega)
    have le := live n (by omega)
    have le' := live (n+1) le_rfl
    have t : q n ≤ min (q n) (m:ℤ) + e n := by omega
    have g := mul_le_mul_of_nonneg_left t (sq_nonneg (p-1))
    have u := congrArg (fun z : ℤ => (p-1)*z) en
    dsimp at u
    rw [series,series,pow_succ p n]
    unfold gain at *
    linarith only [g,u,h]

theorem optimal {p : ℤ} (hp : 1 ≤ p) {m d n : ℕ} {q k b e : ℕ → ℤ}
    (hq : ∀ j ≤ n, ∑ i ∈ range j, q i ≤ d)
    (hk : ∀ i < n, 2*q i ≤ k i)
    (hb : ∀ i < n, b i ≤ 2*(m:ℤ)+1)
    (balance : ∀ i < n, e (i+1) + k i = e i + b i)
    (live : ∀ i ≤ n, 0 ≤ e i) :
    series p (gain p q k b) n - (p-1) * p^n * e 0 ≤
      (p-1)^2 * series p (front m d) n := by
  have h := amortize hp hk hb balance live
  have a := mul_le_mul_of_nonneg_left (maximize hp (m:=m) hq) (sq_nonneg (p-1))
  have l := mul_nonneg (sub_nonneg.mpr hp) (live n le_rfl)
  linarith only [a,h,l]

theorem attained (p : ℤ) (m d n : ℕ) :
    series p (gain p (front m d) (fun i => 2*front m d i) (fun i => 2*front m d i)) n =
      (p-1)^2 * series p (front m d) n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,series,ih]
    unfold gain;ring

end SpectralFlags
