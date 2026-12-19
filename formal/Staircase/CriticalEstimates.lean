import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Quantitative parts of the critical-pinch construction:
the exact Euclidean determinant test and the resonant scalar iteration.
The critical maps and attractor are not defined in this module. -/

noncomputable section
open scoped BigOperators
open Finset Real

namespace Staircase.CriticalEstimates

private theorem quad_ge {A B C : ℝ} (a : 0≤A) (c : A=0 → 0≤C)
    (d : B^2≤A*C) (x y : ℝ) : 0≤A*x^2+2*B*x*y+C*y^2 := by
  rcases a.eq_or_lt with h|h
  · have hz : A=0 := h.symm
    have hb : B=0 := by
      rw [hz,zero_mul] at d
      nlinarith [sq_nonneg B]
    rw [hz,hb]
    convert mul_nonneg (c hz) (sq_nonneg y) using 1; ring
  · have e : A*(A*x^2+2*B*x*y+C*y^2)=(A*x+B*y)^2+(A*C-B^2)*y^2 := by ring
    have ne : 0≤A*(A*x^2+2*B*x*y+C*y^2) := by
      rw [e]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr d) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right ne h

/-- The exact critical determinant criterion on the plane,
stated in squared Euclidean norms without appealing to a norm-type
equivalence or to a numerical singular-value computation. -/
theorem triangular_euclidean {b r a e d : ℝ}
    (bp : 0<b) (ba : b≤a) (ar : a≤r) (bd : b≤d) (dr : d≤r)
    (hl : b^2*e^2≤(a^2-b^2)*(d^2-b^2))
    (hu : r^2*e^2≤(r^2-a^2)*(r^2-d^2)) (x y : ℝ) :
    b^2*(x^2+y^2)≤(a*x+e*y)^2+(d*y)^2 ∧
      (a*x+e*y)^2+(d*y)^2≤r^2*(x^2+y^2) := by
  have m : 0≤a^2-b^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ba) (show 0≤a+b by linarith)]
  have q : 0≤r^2-a^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ar) (show 0≤r+a by linarith)]
  have d0 : 0≤d^2-b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr bd) (show 0≤d+b by linarith)]
  have d1 : 0≤r^2-d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr dr) (show 0≤r+d by linarith)]
  constructor
  · have t := quad_ge (A:=a^2-b^2) (B:=a*e) (C:=d^2+e^2-b^2) m
      (fun _ => by linarith [sq_nonneg e]) (by nlinarith only [hl]) x y
    nlinarith only [t]
  · have t := quad_ge (A:=r^2-a^2) (B:=-(a*e)) (C:=r^2-d^2-e^2) q
      (fun h => by
        rw [h,zero_mul] at hu
        have rr : 0<r := (bp.trans_le ba).trans_le ar
        have ep : e=0 := by
          by_contra n
          exact hu.not_gt (mul_pos (sq_pos_of_pos rr) (sq_pos_of_ne_zero n))
        rw [ep]
        simpa using d1)
      (by nlinarith only [hu]) x y
    nlinarith only [t]

/-- Normalizing the critical orbit by b^n leaves a scalar recursion.
When the multiplier defects have summable first moment the resonant
term contributes linear growth, with a uniformly bounded remainder. -/
theorem linear_resonance_bound (s v : ℕ→ℝ) {c : ℝ}
    (s0 : ∀ n,0≤s n) (v0 : 0≤v 0) (c0 : 0≤c)
    (hs : Summable (fun n : ℕ => ((n:ℝ)+1)*s n))
    (step : ∀ n,v (n+1)=(1+s n)*v n+c) :
    ∀ n, |v n-c*n|≤v 0+(v 0+c)*exp (∑' j,s j)*(∑' j : ℕ,((j:ℝ)+1)*s j) := by
  have ssum : Summable s := Summable.of_nonneg_of_le s0
    (fun n => by nlinarith [mul_nonneg (show (0:ℝ)≤n by positivity) (s0 n)]) hs
  let S := ∑' n,s n
  have up (n : ℕ) : v n ≤ (v 0+c*n)*exp (∑ j∈range n,s j) := by
    induction n with
    | zero => simp
    | succ n hn =>
      have sp : 1+s n≤exp (s n) := by simpa only [add_comm] using add_one_le_exp (s n)
      have h := mul_le_mul_of_nonneg_left hn (show 0≤1+s n by linarith [s0 n])
      have ex : 1≤exp (∑ j∈range (n+1),s j) :=
        one_le_exp (sum_nonneg fun j _ => s0 j)
      rw [step]
      calc
        _ ≤ (1+s n)*((v 0+c*n)*exp (∑ j∈range n,s j))+c := add_le_add_left h _
        _ ≤ exp (s n)*((v 0+c*n)*exp (∑ j∈range n,s j))+c :=
          add_le_add_left (mul_le_mul_of_nonneg_right sp (by positivity)) _
        _ = (v 0+c*n)*exp (∑ j∈range (n+1),s j)+c := by
          rw [sum_range_succ,exp_add]
          ring
        _ ≤ _ := by
          rw [Nat.cast_succ,add_mul]
          nlinarith [mul_le_mul_of_nonneg_left ex c0]
  let C := (v 0+c)*exp S
  have Cp : 0≤C := by dsimp [C]; positivity
  have lin (n : ℕ) : v n≤C*(n+1) := by
    have bb : exp (∑ j∈range n,s j)≤exp S := exp_le_exp.mpr
      (ssum.sum_le_tsum _ fun j _ => s0 j)
    have m : v 0+c*n≤(v 0+c)*(n+1) := by
      nlinarith [mul_nonneg v0 (show (0:ℝ)≤n by positivity)]
    calc
      _ ≤ _ := up n
      _ ≤ ((v 0+c)*(n+1))*exp S := mul_le_mul m bb (exp_pos _).le (by positivity)
      _ = _ := by dsimp [C]; ring
  have vp (n : ℕ) : 0≤v n := by
    induction n with
    | zero => exact v0
    | succ n ih => rw [step]; exact add_nonneg (mul_nonneg (by linarith [s0 n]) ih) c0
  have telesc (n : ℕ) : v n-c*n = v 0+∑ j∈range n,s j*v j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [step,sum_range_succ,Nat.cast_succ,←add_assoc,←ih]
      ring
  let D := v 0+C*(∑' j : ℕ,((j:ℝ)+1)*s j)
  intro n
  change |v n-c*n|≤D
  rw [telesc,abs_of_nonneg (add_nonneg v0 (sum_nonneg fun j _ => mul_nonneg (s0 j) (vp j)))]
  apply add_le_add_right
  calc
    _ ≤ ∑ j∈range n, C*((j+1:ℝ)*s j) := by
      apply sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left (lin j) (s0 j)
      exact h.trans_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun j _ => mul_nonneg (by positivity) (s0 j)) Cp


/-- Match the shear and the two diagonal margins in the critical
example. A squared bound on the off-diagonal entry is sufficient. -/
theorem calibrated_triangular {b r a e d ε t K : ℝ}
    (bp : 0<b) (br : b<r) (ep : 0≤ε) (t0 : 0≤t) (t1 : t≤1)
    (small : 3*ε≤(r-b)/2) (shear : K^2*ε≤(r-b)/2)
    (alo : b+ε*t≤a) (ahi : a≤b+3*ε) (dd : d=r-ε*t)
    (ee : e^2≤K^2*ε^2*t) (x y : ℝ) :
    b^2*(x^2+y^2)≤(a*x+e*y)^2+(d*y)^2 ∧
      (a*x+e*y)^2+(d*y)^2≤r^2*(x^2+y^2) := by
  have et : 0≤ε*t := mul_nonneg ep t0
  have et1 : ε*t≤ε := mul_le_of_le_one_right ep t1
  have hba : b≤a := by linarith
  have har : a≤r := by linarith
  have hbd : b≤d := by linarith
  have hdr : d≤r := by linarith
  have r0 : 0≤r := by linarith
  have half : 0≤(r-b)/2 := by linarith
  have L₁ : 2*b*(ε*t)≤a^2-b^2 := by
    calc
      _ ≤ (a+b)*(a-b) := mul_le_mul (by linarith) (by linarith) et (by linarith)
      _ = _ := by ring
  have L₂ : 2*b*((r-b)/2)≤d^2-b^2 := by
    calc
      _ ≤ (d+b)*(d-b) := mul_le_mul (by linarith) (by linarith) half (by linarith)
      _ = _ := by ring
  have U₁ : r*((r-b)/2)≤r^2-a^2 := by
    calc
      _ ≤ (r+a)*(r-a) := mul_le_mul (by linarith) (by linarith) half (by linarith)
      _ = _ := by ring
  have U₂ : r*(ε*t)≤r^2-d^2 := by
    calc
      _ ≤ (r+d)*(r-d) := mul_le_mul (by linarith) (by linarith) et (by linarith)
      _ = _ := by ring
  have Sh : e^2≤((r-b)/2)*(ε*t) := by
    have h := mul_le_mul_of_nonneg_right shear et
    nlinarith only [ee,h]
  apply triangular_euclidean bp hba har hbd hdr
  · calc
      _ ≤ b^2*(((r-b)/2)*(ε*t)) := mul_le_mul_of_nonneg_left Sh (sq_nonneg _)
      _ ≤ (2*b*(ε*t))*(2*b*((r-b)/2)) := by
        have p : 0≤b^2*(((r-b)/2)*(ε*t)) := by positivity
        nlinarith [p]
      _ ≤ _ := mul_le_mul L₁ L₂ (by positivity) (by nlinarith [L₁])
  · calc
      _ ≤ r^2*(((r-b)/2)*(ε*t)) := mul_le_mul_of_nonneg_left Sh (sq_nonneg _)
      _ = (r*((r-b)/2))*(r*(ε*t)) := by ring
      _ ≤ _ := mul_le_mul U₁ U₂ (by positivity) (by nlinarith [U₁])

/-- Once the horizontal coordinate is v_n*b^n with v_n=c*n+O(1),
the adjacent enclosing intervals separate by a constant times n*b^n. -/
theorem eventually_separated_windows {b c D : ℝ} (bp : 0<b) (b1 : b<1) (cp : 0<c) :
    ∃ k : ℝ, 0<k ∧ ∃ N : ℕ, ∀ n≥N,
      k*n*b^n ≤ b^n*(c*n-D)-b^(n+1)*(c*((n:ℝ)+1)+D) := by
  let k := c*(1-b)/2
  have kp : 0<k := div_pos (mul_pos cp (sub_pos.mpr b1)) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt ((D+b*(c+D))/k)
  refine ⟨k,kp,N,fun n hn => ?_⟩
  have h := (div_lt_iff₀ kp).mp
    (hN.trans_le (show (N:ℝ)≤n by exact_mod_cast hn))
  rw [pow_succ]
  have e : b^n*(c*n-D)-b^n*b*(c*((n:ℝ)+1)+D) =
      b^n*(2*k*n-(D+b*(c+D))) := by dsimp [k]; ring
  rw [e,mul_comm (k*n)]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [h]) (pow_nonneg bp.le _)


/-- The bound can be chosen independently of the initial point and
the variable defect sequence under a uniform geometric majorant. -/
theorem uniform_resonance_geometric {P : Type*} (s v : P→ℕ→ℝ) {c C η M : ℝ}
    (C0 : 0≤C) (η0 : 0≤η) (η1 : η<1) (M0 : 0≤M) (c0 : 0≤c)
    (s0 : ∀ p n,0≤s p n) (upper : ∀ p n,s p n≤C*η^n)
    (v0 : ∀ p,0≤v p 0 ∧ v p 0≤M)
    (step : ∀ p n,v p (n+1)=(1+s p n)*v p n+c) :
    ∃ D : ℝ, 0≤D ∧ ∀ p n, |v p n-c*n|≤D := by
  let S : ℕ→ℝ := fun n => C*η^n
  let T : ℕ→ℝ := fun n => ((n:ℝ)+1)*S n
  have small : ‖η‖<1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg η0] using η1
  have hs : Summable S := (summable_geometric_of_norm_lt_one small).mul_left C
  have ht : Summable T := by
    have h1 : Summable (fun n : ℕ => (n:ℝ)*η^n) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 small
    have u := ((h1.add (summable_geometric_of_norm_lt_one small)).mul_left C)
    refine u.congr fun n => ?_
    dsimp [T,S]
    ring
  have sP (p : P) : Summable (s p) := Summable.of_nonneg_of_le (s0 p) (upper p) hs
  have hP (p : P) : Summable (fun n : ℕ => ((n:ℝ)+1)*s p n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (s0 p n))
      (fun n => mul_le_mul_of_nonneg_left (upper p n) (by positivity)) ht
  have Sp : 0≤∑' j,S j := tsum_nonneg fun j => mul_nonneg C0 (pow_nonneg η0 _)
  have Tp : 0≤∑' j,T j := tsum_nonneg fun j => mul_nonneg (by positivity)
    (mul_nonneg C0 (pow_nonneg η0 _))
  have Dp : 0≤M+(M+c)*exp (∑' j,S j)*(∑' j,T j) := by positivity
  refine ⟨_,Dp,fun p n => (linear_resonance_bound (s p) (v p) (s0 p)
    (v0 p).1 c0 (hP p) (step p) n).trans ?_⟩
  have sL := (sP p).tsum_le_tsum (upper p) hs
  have tL := (hP p).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (upper p n) (by positivity)) ht
  have u := mul_le_mul (add_le_add_left (v0 p).2 c) (exp_le_exp.mpr sL)
    (exp_pos _).le (add_nonneg M0 c0)
  exact add_le_add (v0 p).2 (mul_le_mul u tL (tsum_nonneg fun n =>
    mul_nonneg (by positivity) (s0 p n)) (by positivity))


/-- The horizontal gap estimate is uniform between any two allowed
initial points on neighboring shelves, under a common geometric
bound on the normalized orbit coefficients. -/
theorem uniform_adjacent_gap {P : Type*} (s v : P→ℕ→ℝ) {b c C η M : ℝ}
    (bp : 0<b) (b1 : b<1) (C0 : 0≤C) (η0 : 0≤η) (η1 : η<1)
    (M0 : 0≤M) (cp : 0<c) (s0 : ∀ p n,0≤s p n)
    (upper : ∀ p n,s p n≤C*η^n) (v0 : ∀ p,0≤v p 0 ∧ v p 0≤M)
    (step : ∀ p n,v p (n+1)=(1+s p n)*v p n+c) :
    ∃ D k : ℝ, 0≤D ∧ 0<k ∧
      (∀ p n, |v p n-c*n|≤D) ∧
      ∃ N : ℕ, ∀ n≥N, ∀ p q, k*n*b^n≤b^n*v p n-b^(n+1)*v q (n+1) := by
  obtain ⟨D,D0,hd⟩ := uniform_resonance_geometric s v C0 η0 η1 M0 cp.le s0 upper v0 step
  obtain ⟨k,kp,N,hN⟩ := eventually_separated_windows (D:=D) bp b1 cp
  refine ⟨D,k,D0,kp,hd,N,fun n hn p q => (hN n hn).trans ?_⟩
  have pl : c*n-D≤v p n := by linarith [(abs_le.mp (hd p n)).1]
  have qu : v q (n+1)≤c*((n:ℝ)+1)+D := by
    have h := (abs_le.mp (hd q (n+1))).2
    push_cast at h
    linarith
  exact sub_le_sub (mul_le_mul_of_nonneg_left pl (pow_nonneg bp.le _))
    (mul_le_mul_of_nonneg_left qu (pow_nonneg bp.le _))

end Staircase.CriticalEstimates
