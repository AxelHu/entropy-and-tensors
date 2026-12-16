import PowerCrust.Code

/-! After an arbitrarily long linear prefix the nonlinear observable is almost squared. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

lemma run_X (k : ℕ) (z : E) : (run k z).1 = p^(2*(k+1)) * Q z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show run (k+1) z = F (run k z) from Function.iterate_succ_apply' F _ _]
    dsimp only [F]
    rw [ih,←mul_assoc,←pow_add,show 2+2*(k+1)=2*(k+1+1) by omega]

lemma run_Y (k : ℕ) {z : E} (hz : z ∈ K) :
    0 ≤ (run k z).2.1 ∧ (run k z).2.1 ≤ p^(8*k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    exact (K_sub (K_right hz)).2.1
  | succ k ih =>
    rw [show run (k+1) z = F (run k z) from Function.iterate_succ_apply' F _ _]
    dsimp only [F]
    rw [Nat.mul_add,Nat.mul_one,pow_add,mul_comm (p^(8*k))]
    exact ⟨mul_nonneg (pw 8).le ih.1,mul_le_mul_of_nonneg_left ih.2 (pw 8).le⟩

lemma φ_quadratic (x : ℝ) : x^2 - (x^2)^2 ≤ φ x ∧ φ x ≤ x^2 := by
  unfold φ
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [show 0 ≤ x^6 by positivity,sq_nonneg (x^2)]

lemma square_zoom (δ : ℝ) (hδ : 0 < δ) : ∃ k : ℕ, ∀ x ∈ K,
    p^(4*(k+1)) * ((Q x)^2 - δ) ≤ Q (run k x) ∧
    Q (run k x) ≤ p^(4*(k+1)) * ((Q x)^2 + δ) := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ/16 by positivity) pl
  let k := n+2
  have hp := pw (4*(k+1))
  have hsmall := (pm (show n ≤ 4*(k+1) by dsimp [k];omega)).trans hn.le
  have ha : p^(8*k) ≤ p^(4*(k+1))*δ := calc
    _ ≤ p^(4*(k+1)+n) := pm (by dsimp [k]; omega)
    _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  refine ⟨k,?_⟩
  intro x hx
  have e : (run k x).1^2 = p^(4*(k+1)) * (Q x)^2 := by
    rw [run_X,mul_pow,←pow_mul,show 2*(k+1)*2 = 4*(k+1) by omega]
  have hu : ((Q x)^2)^2 ≤ 16 := by
    have h := Qbound (K_sub hx)
    nlinarith [sq_nonneg (Q x),pow_le_pow_left₀ h.1 h.2 4]
  have hl : ((run k x).1^2)^2 ≤ p^(4*(k+1))*δ := by
    rw [e,mul_pow,sq (p^_),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact (mul_le_mul_of_nonneg_left hu hp.le).trans (by linarith)
  obtain ⟨h₁,h₂⟩ := φ_quadratic (run k x).1
  have hz := run_Y k hx
  change _ ≤ φ (run k x).1 + (run k x).2.1 ∧ φ (run k x).1 + (run k x).2.1 ≤ _
  constructor <;> linarith
end

end PowerCrust
