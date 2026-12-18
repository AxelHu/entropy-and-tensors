import PrefixColours.Budget
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! The convergence part of prefix stability: an order-one proportional
deficit at a late size costs a fixed amount throughout a preceding
window, contradicting summable weighted deficits. -/

noncomputable section
open Finset Filter
open scoped Topology

namespace PrefixColours.Stability

def deficit (r : ℝ) (z : ℕ→ℝ) (n : ℕ) : ℝ :=
  max 0 (r*n-z n)*g n

private theorem g_nonneg (n : ℕ) : 0≤g n := by unfold g; positivity

private theorem weighted_deficit_sum {C : ℕ×ℕ→α} [DecidableEq α]
    (s : separate C) {c : ℝ} (hc : 0≤c)
    (bound : ∀ n, ((symbols C n).card:ℝ)≤Real.sqrt 2*n+c) :
    Summable (deficit (Real.sqrt 2) (fun n => (symbols C n).card)) := by
  let r := Real.sqrt 2
  let z (n : ℕ) := ((symbols C n).card:ℝ)
  let D := deficit r z
  have r0 : 0≤r := Real.sqrt_nonneg _
  have sumLE (N : ℕ) : ∑ n ∈ pts N, D n≤2+r+2*c := by
    have h1 : z N*(1/((N:ℝ)+1))≤r+c := by
      rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      nlinarith [bound N,mul_nonneg hc (show (0:ℝ)≤N by positivity)]
    have e : ∑ n ∈ pts N, (r*n-z n)*g n =
        r * harmonic N-∑ n ∈ pts N, z n*g n := by
      unfold harmonic
      rw [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro n hn
      have np : 0<n := (mem_Ico.mp hn).1
      have eq : (n:ℝ)*g n = 1/((n:ℝ)+1) := by unfold g; field_simp
      rw [←eq]
      ring
    have h2 : ∑ n ∈ pts N, (r*n-z n)*g n ≤ 2+r+c := by
      rw [e]
      linarith [prefix_budget s N]
    have h3 : ∑ n ∈ pts N, D n ≤
        ∑ n ∈ pts N, ((r*n-z n)*g n+c*g n) := by
      apply sum_le_sum
      intro n _
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right
        (max_le (by linarith [bound n]) (le_add_of_nonneg_right hc)) (g_nonneg n)
    rw [sum_add_distrib,←mul_sum] at h3
    linarith [mul_le_mul_of_nonneg_left (pts_g N) hc]
  change Summable D
  apply summable_of_sum_range_le (c:=2+r+2*c) (fun n => mul_nonneg (le_max_left _ _) (g_nonneg n))
  intro N
  have h0 : D 0=0 := by simp [D,deficit,g]
  cases N with
  | zero => simp; linarith
  | succ n =>
    have e : ∑ j ∈ range (n+1), D j=∑ j ∈ pts n, D j := by
      unfold pts
      rw [sum_Ico_eq_sub _ (by omega),sum_range_one,h0,sub_zero]
    change (∑ j ∈ range (n+1), D j) ≤ 2+r+2*c
    rw [e]
    exact sumLE n

private theorem interval_small {D : ℕ→ℝ} (d0 : ∀ n, 0≤D n) (hs : Summable D) {ε : ℝ}
    (ep : 0<ε) : ∃ M, ∀ a b : ℕ, M≤a → a≤b → (∑ n ∈ Ico a b, D n)<ε := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hs.tendsto_sum_tsum_nat.eventually_const_lt (show (∑' n,D n)-ε<∑' n,D n by linarith))
  refine ⟨M,fun a b ha hab => ?_⟩
  have u := hs.sum_le_tsum (range b) (fun n _ => d0 n)
  rw [sum_Ico_eq_sub _ hab]
  linarith [hM a ha]

/-- If the near-optimal ceiling holds at all sizes up to an additive
constant, the prefix ratio actually converges to sqrt 2. -/
theorem stability_ratio {C : ℕ×ℕ→α} [DecidableEq α] (proper : separate C)
    {c : ℝ} (hc : 0≤c)
    (bound : ∀ n, ((symbols C n).card:ℝ)≤Real.sqrt 2*n+c) :
    Tendsto (fun n : ℕ => (((symbols C n).card:ℝ)/n)) atTop (𝓝 (Real.sqrt 2)) := by
  let r := Real.sqrt 2
  let z (n : ℕ) := ((symbols C n).card:ℝ)
  let D := deficit r z
  have d0 (n : ℕ) : 0≤D n := mul_nonneg (le_max_left _ _) (g_nonneg n)
  have r0 : 0≤r := Real.sqrt_nonneg _
  have zmono : Monotone z := fun i j h => by
    change ((symbols C i).card:ℝ)≤((symbols C j).card:ℝ)
    exact_mod_cast Finset.card_le_card (symbols_mono C h)
  change Tendsto (fun n : ℕ => z n/(n:ℝ)) atTop (𝓝 r)
  apply tendsto_order.2
  constructor
  · intro b hb
    let ε := r-b
    have ep : 0<ε := sub_pos.mpr hb
    obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (2*r/ε))
    have kp : 0<k := by exact_mod_cast ((show (0:ℝ)<2 by norm_num).trans
      ((le_max_left _ _).trans_lt hk))
    have k2 : 2≤k := by exact_mod_cast ((le_max_left (2:ℝ) _).trans hk.le)
    have ke : r≤ε/2*k := by
      have h := (div_lt_iff₀ ep).mp ((le_max_right _ _).trans_lt hk)
      linarith
    have δpos : 0<ε/(8*(k:ℝ)) := by positivity
    obtain ⟨M,hM⟩ := interval_small d0 (weighted_deficit_sum proper hc bound) δpos
    refine eventually_atTop.mpr ⟨2*(M+k+1),fun n hn => ?_⟩
    have npn : 0<n := by omega
    have np : (0:ℝ)<n := by exact_mod_cast npn
    by_contra! bad
    have bz : z n≤b*n := (div_le_iff₀ np).mp bad
    let q := n/k
    have qmul : q*k≤n := Nat.div_mul_le_self n k
    have q2 : 2*q≤n := by
      rw [Nat.mul_comm 2 q]
      exact (Nat.mul_le_mul_left q k2).trans qmul
    have qn : q≤n := by omega
    have qq : 1≤q := (Nat.le_div_iff_mul_le kp).mpr (by omega)
    have nk : n≤2*(q*k) := by
      have e := Nat.mod_add_div n k
      have h := Nat.mod_lt n kp
      have kq : k≤q*k := by simpa using Nat.mul_le_mul_right k qq
      rw [Nat.mul_comm k (n/k)] at e
      change n % k + q*k=n at e
      omega
    let A := n-q
    have MA : M≤A := by dsimp [A]; omega
    have An : A≤n := by dsimp [A]; omega
    have Ar : (A:ℝ)=(n:ℝ)-q := by dsimp [A]; exact Nat.cast_sub qn
    have rq : r*q≤ε*n/2 := by
      have h₁ := mul_le_mul_of_nonneg_right ke (show (0:ℝ)≤q by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (show (q:ℝ)*k≤n by exact_mod_cast qmul)
        (show 0≤ε/2 by positivity)
      nlinarith only [h₁,h₂]
    have term (j : ℕ) (hj : j∈Ico A n) : ε/(2*((n:ℝ)+1)) ≤ D j := by
      have ja : (A:ℝ)≤j := by exact_mod_cast (mem_Ico.mp hj).1
      have jn : (j:ℝ)≤n := by exact_mod_cast (mem_Ico.mp hj).2.le
      have jp : 0<j := by
        have h := (mem_Ico.mp hj).1
        dsimp [A] at h
        omega
      have h₁ := mul_le_mul_of_nonneg_left ja r0
      have h₂ := zmono (mem_Ico.mp hj).2.le
      have d : ε*n/2 ≤ r*j-z j := by
        rw [Ar] at h₁
        dsimp [ε] at rq ⊢
        nlinarith
      have gw : g n≤g j := by
        unfold g
        exact one_div_le_one_div_of_le (by positivity : (0:ℝ)<(j:ℝ)*(j+1))
          (mul_le_mul jn (by linarith) (by positivity) (by positivity))
      have heq : ε/(2*((n:ℝ)+1)) = (ε*n/2)*g n := by unfold g; field_simp
      rw [heq]
      exact (mul_le_mul_of_nonneg_left gw (by positivity)).trans
        (mul_le_mul_of_nonneg_right (d.trans (le_max_right _ _)) (g_nonneg j))
    have mass : (q:ℝ)*(ε/(2*((n:ℝ)+1))) ≤ ∑ j ∈ Ico A n,D j := by
      have qcard : #(Ico A n)=q := by rw [Nat.card_Ico]; dsimp [A]; omega
      calc
        _ = ∑ _j ∈ Ico A n, ε/(2*((n:ℝ)+1)) := by rw [sum_const,nsmul_eq_mul,qcard]
        _ ≤ _ := sum_le_sum (fun j hj => term j hj)
    have big : ε/(8*(k:ℝ)) ≤ (q:ℝ)*(ε/(2*((n:ℝ)+1))) := by
      have NQ : (n:ℝ)≤2*((q:ℝ)*k) := by exact_mod_cast nk
      have n1 : (1:ℝ)≤n := by exact_mod_cast npn
      have h₁ : (n:ℝ)+1≤4*((q:ℝ)*k) := by nlinarith
      rw [←mul_div_assoc,(div_le_div_iff₀ (by positivity) (by positivity))]
      nlinarith only [mul_le_mul_of_nonneg_left h₁ ep.le]
    exact ((big.trans mass).not_gt (hM A n MA An))
  · intro b hb
    have e := tendsto_const_div_atTop_nhds_zero_nat c
    obtain ⟨N,hN⟩ := eventually_atTop.mp (e.eventually_lt_const (show 0<b-r by linarith))
    refine eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n from (le_max_right N 1).trans hn)
    apply (div_lt_iff₀ np).mpr
    have lt := (div_lt_iff₀ np).mp (hN n ((le_max_left N 1).trans hn))
    linarith [bound n]


/-- The additive ceiling need only hold eventually. -/
theorem stability_ratio_eventual {C : ℕ×ℕ→α} [DecidableEq α] (proper : separate C)
    {c : ℝ} (bound : ∀ᶠ n in atTop, ((symbols C n).card:ℝ)≤Real.sqrt 2*n+c) :
    Tendsto (fun n : ℕ => (((symbols C n).card:ℝ)/n)) atTop (𝓝 (Real.sqrt 2)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp bound
  let slack := max 0 c+((symbols C M).card:ℝ)
  have sp : 0≤slack := add_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  apply stability_ratio proper sp
  intro n
  rcases le_total M n with hn|hn
  · have hh : c≤slack := (le_max_right _ _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (hM n hn).trans (add_le_add_right hh _)
  · have h₂ : ((symbols C n).card:ℝ)≤((symbols C M).card:ℝ) := by
      exact_mod_cast Finset.card_le_card (symbols_mono C hn)
    have np : (0:ℝ)≤Real.sqrt 2*n := mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg n)
    have cp : (0:ℝ)≤max 0 c := le_max_left _ _
    exact h₂.trans (by dsimp [slack]; linarith)

end PrefixColours.Stability
