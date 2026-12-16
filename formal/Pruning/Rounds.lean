import Pruning.Sweep

/-! After t rounds use the deterministic gain up to t and charge all later rounds. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]
variable {J : Type}

variable [Fintype J]

omit [Fintype I] [Fintype J] [Fintype X] in
theorem budget_step {u v q c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : q + q ≤ 1) (b : ℝ) :
    u * (b + (c - v)) + q * (v * u) ≤ u * (b + (c - v*q)) := by
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg hu hv)
  linarith

omit [Fintype I] [Fintype J] [Fintype X] in
theorem probe_cap {μ : X → ℝ} {L : Mix (X → ℝ)} {A : ℝ}
    (h : Clean A μ L) (x : X) (s : Finset X) :
    probe L x s ≤ μ x * (A * mass μ s) := by
  unfold probe
  rw [← h.mean x,← Mix.right]
  apply Mix.lower (Mix.join h.good h.gain)
  intro ν hn
  refine mul_le_mul_of_nonneg_left ?_ (hn.1 x).1
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun i _ => hn.2 i

theorem rounds {B : J → ℝ} (hb : ∀ j, 1 ≤ B j) {K : ℕ} {b : J → ℕ}
    (hk : 0 < (K : ℝ)) (hK : ∀ j, (b j : ℝ) ≤ K * B j)
    (D : J → List (X → I)) {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    (hm : mass μ univ = 1) (hw : ∀ j, width (b j) (D j) μ)
    {q : ℝ} (hq : q = 2 * Fintype.card J / K) (hc : q + q ≤ 1) (n : ℕ) :
    ∃ L : Mix (X → ℝ), Clean ((∏ j, B j)^n) μ L ∧
      (∀ j, L.all (width (2*K) ((D j).take n))) ∧
      (∀ j x, debt (2*K) (D j) L x ≤ q^n * μ x) ∧
      ∀ t : ℕ, t ≤ n → ∀ x s, probe L x s ≤
        μ x * ((∏ j, B j)^t * mass μ s + (q^t - q^n)) := by
  have hq0 : 0 ≤ q := by rw [hq];positivity
  induction n with
  | zero =>
    refine ⟨.sure μ,?_,?_,?_,?_⟩
    · rw [pow_zero]
      exact ⟨fun i => ⟨hp i,id⟩,fun i => (one_mul _).ge,fun _ => rfl⟩
    · intro j
      exact True.intro
    · intro j x
      simp only [debt,Mix.avg,pow_zero,one_mul]
      exact mul_le_of_le_one_right (hp x) ((mass_le hp _).trans_eq hm)
    intro t ht x s
    simp [show t = 0 by omega,probe,Mix.avg]
  | succ n ih =>
    obtain ⟨L,hL,w,d,e⟩ := ih
    let c x := q^n * μ x
    let p x := 2*c x / K
    have cn x : 0 ≤ c x := mul_nonneg (pow_nonneg hq0 _) (hp x)
    have pn x : 0 ≤ p x := div_nonneg (mul_nonneg (by norm_num) (cn x)) hk.le
    have pe x : (#(univ : Finset J):ℝ) * p x = q * c x := by
      rw [hq,card_univ]
      unfold p
      ring
    have he x : c x + c x ≤ p x * K := by
      unfold p
      rw [div_mul_cancel₀ _ hk.ne']
      exact (two_mul _).ge
    have h1 x : (#(univ : Finset J):ℝ) * p x ≤ c x := by
      rw [pe]
      exact mul_le_of_le_one_left (cn x) (by linarith)
    obtain ⟨R,z,_,a,_,g,r⟩ := sweep hb hk hK D hp hw hL n w c p pn he d univ h1
    rw [← pow_succ'] at z
    refine ⟨R,z,fun j => a j (mem_univ j),?_,?_⟩
    · intro j x
      refine (g j (mem_univ j) x).trans_eq ?_
      rw [pe,pow_succ',mul_assoc]
    intro t ht x S
    rcases Nat.eq_or_lt_of_le ht with rfl|hle
    · simpa using probe_cap z x S
    refine (r x S).trans ?_
    rw [pe,pow_succ]
    exact (add_le_add (e t (Nat.le_of_lt_succ hle) x S)
      (le_refl (q*c x))).trans (budget_step (hp x) (pow_nonneg hq0 _) hc _)

end Pruning
