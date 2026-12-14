import QuadraticTPP.Average

/-! The Cohn--Umans obstruction in terms of the central-character formula. -/
noncomputable section
namespace QuadraticTPP
open Subgroup
variable {G : Type*} [Group G] [Finite G]

lemma fourth_root {x g d : ℝ} (h : x^4 ≤ g^4*d) (hg : 0 ≤ g) (hd : 0 ≤ d) :
    x ≤ g*Real.sqrt (Real.sqrt d) := by
  have a : x^2 ≤ g^2 * Real.sqrt d := by
    have e : (g^2 * Real.sqrt d)^2 = g^4*d := by
      rw [mul_pow, Real.sq_sqrt hd, ← pow_mul]
    have h1 := le_trans h e.ge
    exact le_of_sq_le_sq (by rw [← pow_mul]; exact h1) (by positivity)
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; exact a)
    (by positivity)

theorem Form.cube_bound (t : Form G) (h : TPP t.X t.Y t.Z) [Fintype (Additive t.W)] :
    ((Nat.card t.X * Nat.card t.Y * Nat.card t.Z : ℕ) : ℝ) * Nat.card t.W ≤
      (Nat.card G : ℝ) * ∑ ψ : t.toLayer.Dual, t.toLayer.width ψ := by
  obtain ⟨χ,_,d,_⟩ := t.bound h
  let φ : t.toLayer.Dual := ⟨fun x => χ (Additive.toMul x), χ.map_one, fun x y =>
    χ.map_mul (Additive.toMul x) (Additive.toMul y)⟩
  let T := Nat.card t.X * Nat.card t.Y * Nat.card t.Z
  have h4 : T^4 ≤ Nat.card G ^ 4 * (t.twisted χ).index := by
    apply le_of_mul_le_mul_right _ (show 0 < Nat.card (t.twisted χ) from Nat.card_pos)
    rw [mul_assoc _ _ (Nat.card (t.twisted χ)), index_mul_card, ← pow_succ]
    exact Nat.le_of_dvd (pow_pos Nat.card_pos _) d
  have f : (T : ℝ)^4 ≤ (Nat.card G : ℝ)^4 * ((t.twisted χ).index : ℝ) := by
    exact_mod_cast h4
  have g : (T : ℝ) ≤ Nat.card G * Real.sqrt (t.toLayer.width φ) :=
    fourth_root f (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α := ℝ) (Nat.card t.W))).trans
  rw [mul_right_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.toLayer.average φ) (Nat.cast_nonneg _)

end QuadraticTPP
